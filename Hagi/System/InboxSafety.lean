import Mathlib
/-! Минимальная модель входной очереди сообщений HAGI_v2 (`checkpoints/inbox`).
Продюсер (`hagi/data/law_critique.py`): `tmp + os.replace`, никогда не удаляет существующий файл.
Потребитель (`scripts/neuro_symbolic_cycle.py:200-230`): получает список, затем для каждого файла:
долгая работа, чтение, удаление. Доказанный здесь факт: сообщение в состоянии `present` остаётся
`present`, пока ни один потребитель на него не подействовал, сколько бы шагов продюсера ни
произошло за это время. Значит, при ОДНОМ потребителе файл из списка всегда ещё на месте, когда
подходит его очередь; для потери нужен второй потребитель. -/
namespace Hagi.System.Inbox
/-- Состояние одного файла сообщения. -/
inductive St where
  | absent : St
  | present : St
  | consumed : St
  deriving DecidableEq

/-- Действие одного участника над этим файлом. -/
inductive Act where
  | produce : Act
  | consume : Act
  deriving DecidableEq

/-- Продюсер создаёт файл только из `absent`; потребитель удаляет только из `present`. -/
def step : St → Act → St
  | .absent, .produce => .present
  | s, .produce => s
  | .present, .consume => .consumed
  | s, .consume => s

/-- Продюсер не меняет сообщение, которое уже существует
(не перезаписывает и не удаляет его). -/
theorem produce_id (s : St) (h : s ≠ .absent) : step s .produce = s := by
  cases s <;> simp_all [step]

/-- Прогон без `consume` оставляет присутствующее сообщение присутствующим: файл из списка
всё ещё на месте, когда подходит его очередь, как бы долго ни шла прежняя работа. -/
theorem listed_file_survives (s : St) (r : List Act) (h : s = .present)
    (hc : ∀ a ∈ r, a = .produce) : r.foldl step s = .present := by
  subst h
  induction r with
  | nil => rfl
  | cons a r ih =>
    have ha : a = .produce := hc a (List.mem_cons_self ..)
    subst ha
    simp only [List.foldl_cons, step]
    exact ih (fun b hb => hc b (List.mem_cons_of_mem _ hb))
end Hagi.System.Inbox
