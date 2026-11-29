"""AdamMAD (Cheng et al. 2026): second moment via mean|g| instead of E[g^2] — A/B on the toy by
text-patching HybridMuonAdamW.step in memory (HAGI_v2 stays read-only); also HAGI_EMA on/off.
Run from HAGI_v2's root."""
import sys, os, types, toy_common as c
def load(mad: bool):
    s = open(c.om.__file__, encoding="utf-8").read()
    if mad:
        s = s.replace("self.v_v[idx].mul_(b2).add_((1.0 - b2) * g * g)", "self.v_v[idx].mul_(b2).add_((1.0 - b2) * g.abs() * 1.2533)") \
            .replace("upd_v = self._proj_out(lr_a * mh / (vh.sqrt() + eps), Ul, Ur)", "upd_v = self._proj_out(lr_a * mh / (vh + eps), Ul, Ur)")
    mod = types.ModuleType("hagi.models.optimal_lm_mad" if mad else "hagi.models.optimal_lm_plain"); mod.__file__ = c.om.__file__
    sys.modules[mod.__name__] = mod; exec(compile(s, mod.__file__, "exec"), mod.__dict__); return mod
print(f"AdamW   CE {c.run(load(False)):.4f}"); print(f"AdamMAD CE {c.run(load(True)):.4f}")
os.environ["HAGI_EMA"] = "0"; print(f"HAGI_EMA=0 CE {c.run():.4f}")
