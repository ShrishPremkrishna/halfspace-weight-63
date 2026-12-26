#!/bin/bash
# check.sh [record] : clean build of everything against the prebuilt mathlib (errors and warnings fail), then compare the definitions, statements and axioms with audit.txt.
# KEEP=1 keeps the files in .out that were built from the same sources. The other settings are those of build.py: LEAN_PACKAGE_DIR, JOBS.
cd "$(dirname "$0")" || exit 1; [ -n "$KEEP" ] || rm -rf .out; unset DRAFT
python3 - <<'P' || exit 1
import glob, re, sys
word = lambda w: re.compile(r"(?<![A-Za-z_])(?:" + w + r")(?![A-Za-z_])")
FORBIDDEN = word(r"sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|opaque|debug\.[A-Za-z]+|bv_decide|nativeDecide|[a-zA-Z.]*(?:reduceBool|reduceNat|ofReduceBool|ofReduceNat|trustCompiler)")
LANGUAGE = word(r"elab|elab_rules|by_elab|macro|macro_rules|syntax|notation3?|infix[lr]?|prefix|postfix|run_(?:cmd|meta|tac|elab)|initialize|d?simproc|csimp|addDecl[A-Za-z]*|modifyEnv|setEnv|instance|local|scoped|attribute|unexpander|delab")
OPTION = re.compile(r"set_option (?!(?:maxRecDepth|maxHeartbeats) )")
bad = []
for f in sorted(glob.glob("Half/*.lean")):
    text = re.sub(r"/-.*?-/", lambda m: "\n" * m[0].count("\n"), open(f).read(), flags=re.S)
    for i, l in enumerate(text.split("\n"), 1):
        l = l.split("--")[0]
        why = "forbidden word" if FORBIDDEN.search(l) or re.search(r"\+ *native|native *:=", l) else "changes the language" if LANGUAGE.search(l) else "option" if OPTION.search(l) else ""
        if why and not l.startswith("#print axioms"): bad.append(f"FAIL: {why}: {f}:{i}: {l.strip()[:200]}")
if bad: sys.exit("\n".join(bad))
P
python3 build.py || exit 1
if tr '\n' ' ' < .out/Half/Audit.log | grep -oE 'depends on axioms: *\[[^]]*\]' | grep -oE '\[.*\]' | tr -d '[] ' | tr ',' '\n' | grep -vxE 'propext|Classical.choice|Quot.sound'; then echo "FAIL: an axiom that is not standard"; exit 1; fi
[ "$1" = record ] && cp .out/Half/Audit.log audit.txt
diff .out/Half/Audit.log audit.txt || { echo "FAIL: audit.txt"; exit 1; }
echo "OK: no errors, no warnings, standard axioms"
