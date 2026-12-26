#!/usr/bin/env python3
"""Print the statements that a reviewer must read, without their proofs.

usage: trusted_statements.py [--short] [OUTPUT.md]
       trusted_statements.py --check     print nothing

--short prints the first three parts only: what the rule checker guarantees for one obligation.

Isabelle checks the proofs.  What it cannot check is that the definitions and the statements say what
they should.  This script collects them from the theories, in the order in which they are best read.
It fails if one of them does not exist any more, or if a theory contains an axiom or an unfinished proof.
"""
import os, re, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

PARTS = [
 ("Behaviors, and the meaning of the temporal quantifiers",
  "Equation (49) of \"The Temporal Logic of Actions\". Everything else is relative to these definitions.",
  [("Behaviors", "state behavior suffix changes stops_at collapse stut_eq"),
   ("Formulas", "statefun action formula valid Init Step Always Eventually square angle ENABLED WF SF independent_sf"
                " equal_except Equal_except"),
   ("Temporal_Quantifiers", "EE AA")]),
 ("The terms of the rule checker, and their meaning",
  "The OCaml code that translates an obligation of tlapm to these terms is trusted: each expression must "
  "be sent to a term with the same meaning. A variable is a number, the innermost one being 0.",
  [("checker/Syntax", "sym param_level tm mk_neq mk_dia mk_AA mk_angle mk_dia_angle mk_WF mk_SF"),
   ("checker/Evaluation", "ins Ins two tla_interpretation seen outer bind eval holds")]),
 ("What the checker guarantees",
  "The definition of `check` need not be read: the theorem is about it. The hypothesis on the facts "
  "called derived is the subject of the next part.",
  [("Kernel_Axioms", "tla_numbers tla_values"),
   ("checker/Checker", "hyp obligation rule assumption assumptions"),
   ("checker/Checker_Soundness", "Inss satisfies_assumptions fact_holds derived_facts_ok valid_obligation"),
   ("checker/Closed_Formulas", "standard_interpretation checker_sound")]),
 ("Proofs, obligations and marks",
  "A model of the proofs of TLA+ and of the obligations that tlapm generates for them. The model must "
  "agree with the code: see the table in proofs/README.md.",
  [("proofs/Contexts", "denotations Rigid_eq closed rigid time origin derived purpose hyp Later sat domain assumed"
                       " axiom given marked right accepted"),
   ("proofs/Proof_Trees", "entry assertion citation proof_tree Sequent Exist formula assumptions hyps_of"
                          " keeps_always check_time_change prove_assertion use_assertion named defined_time"
                          " time_of_name name_time cited cited_time is_alias names_last use_fact set_usable is_usable"
                          " change_usable pick_entries obligations timed entry_timed assertion_timed well_timed"
                          " scope proof_sound"),
   ("proofs/Modules", "module_unit name_if theorem_scope after module_obligations theorems well_formed module_sound"),
   ("proofs/Proof_Steps", "By By_Only Case Have Take Witness"),
   ("proofs/Instance", "denotation kind allowed shifted same_rigid same_now variables behavior_of"
                       " agree only_variables checker_obligation_accepted")]),
 ("The time of a formula, and ENABLED", "",
  [("proofs/Times", "always always_sound"),
   ("proofs/Enabled_Rules", "denotations_now Now_eq state_level Enabled assumption_state_level holds_for_every_next_state"
                            " ENABLEDrules"),
   ("proofs/Composition", "Cdot assumption_constant cdot_rule")]),
 ("Two theorems of the library for auxiliary variables", "Proved here from the semantics, independently of the TLA+ proofs.",
  [("proofs/Auxiliary_Library", "tla_functions Possible_Array Prophecy_Array Prophecy_Array_exists Before StutterBefore")]),
 ("The values of TLA+ as sets",
  "This part uses the axioms of ZFC_in_HOL. The previous ones use no axiom beyond those of Isabelle/HOL.",
  [("zfc/TLA_Values", "num number plus minus Nat tuple string_value truth is_true numeral_value meaning"
                      " checker_sound_ZFC TRACE_ZFC INSERT_ZFC Trace_unfolded Insert_unfolded")]),
]

SYMBOLS = {
 "Rightarrow": "⇒", "Longrightarrow": "⟹", "longrightarrow": "⟶", "longleftrightarrow": "⟷", "And": "⋀",
 "rightarrow": "→", "mapsto": "↦", "equiv": "≡", "lambda": "λ", "forall": "∀", "exists": "∃", "nexists": "∄", "and": "∧",
 "or": "∨", "not": "¬", "noteq": "≠", "in": "∈", "notin": "∉", "le": "≤", "ge": "≥", "times": "×", "union": "∪",
 "Union": "⋃", "inter": "∩", "subseteq": "⊆", "circ": "∘", "box": "□", "diamond": "◇", "langle": "⟨", "rangle": "⟩",
 "lbrakk": "⟦", "rbrakk": "⟧", "Turnstile": "⊨", "turnstile": "⊢", "natural": "♮", "approx": "≈", "simeq": "≃",
 "oplus": "⊕", "ominus": "⊖", "dots": "…", "cdot": "⋅", "open": "", "close": "", "comment": "--",
 "bold": "", "sub": "_", "bsub": "_{", "esub": "}", "bsup": "^", "esup": "", "emph": "", "infinity": "∞", "undefined": "undefined",
 "V": "𝒱", "I": "ℐ", "B": "ℬ", "P": "𝒫", "sigma": "σ", "tau": "τ", "rho": "ρ", "xi": "ξ", "beta": "β", "Gamma": "Γ",
 "Delta": "Δ", "omega": "ω", "phi": "φ", "alpha": "α",
}
HEAD = r"(?:definition|abbreviation|fun|primrec|datatype|type_synonym|locale|theorem|corollary|lemma)\b"

def unicode(text):
    text = re.sub(r"\\<\^verbatim>", "", text)
    def one(m):
        if m[1] not in SYMBOLS: sys.exit("unknown symbol: " + m[0])
        return SYMBOLS[m[1]]
    return re.sub(r"\\<\^?(\w+)>", one, text)

def statement(theory, name):
    """The text of the definition or theorem NAME, up to its proof."""
    path = os.path.join(ROOT, theory + ".thy")
    source = open(path).read()
    pattern = (r"^" + HEAD + r"(?: \((?:in \w+|input|\w+)\))? (?:\([^)\n]*\) |'\w+ )?" + re.escape(name)
               + r"(?=[\s:\[=(]|$)")
    found = [m.start() for m in re.finditer(pattern, source, re.M)]
    if len(found) != 1: sys.exit(f"{theory}: {len(found)} definitions of {name}")
    lines, quotes = [], 0
    is_theorem = re.match(r"theorem|corollary|lemma", source[found[0]:])
    for line in source[found[0]:].split("\n"):
        if lines and quotes % 2 == 0:
            if not line.strip() or re.match(HEAD + r"|text\b|end\b|begin\b|context\b", line): break
            if is_theorem and re.match(r"\s*(proof|by|using|unfolding|apply)\b", line): break
        if is_theorem:
            cut = re.search(r"\"\s+(by|using|unfolding)\b", line)
            if cut and (quotes + line[:cut.start() + 1].count('"')) % 2 == 0: line = line[:cut.start() + 1]
        lines.append(line); quotes += line.count('"')
    return unicode("\n".join(lines).rstrip())

def without_text(source):
    """SOURCE without comments, strings, and the contents of cartouches; line breaks are kept."""
    out, depth, closing = [], 0, None
    for token in re.findall(r'\\<open>|\\<close>|\(\*|\*\)|\\.|"|\n|.', source, re.S):
        if token == "\n": out.append(token)
        elif depth == 0 and token in OPENING: closing, depth = OPENING[token], 1
        elif depth == 0: out.append(token)
        elif token == closing: depth -= 1
        elif OPENING.get(token) == closing: depth += 1
    return "".join(out)

OPENING = {"\\<open>": "\\<close>", "(*": "*)", '"': '"'}
UNPROVED = re.compile(r"\b(axiomatization|sorry|oops|oracle|quick_and_dirty)\b")
UNPROVED_ML = re.compile(r"\b(add_axiom\w*|add_oracle|axiomatize\w*|cheat_tac|cheat_proof|make_thm)\b")

def check_sources():
    """No axiom and no unfinished proof in the theories of this directory."""
    for directory, dirs, files in os.walk(ROOT):
        dirs[:] = [d for d in dirs if d not in ("tools", "output")]
        for f in files:
            if f.endswith(".thy") or f == "ROOT":
                source = open(os.path.join(directory, f)).read()
                for text, words in (without_text(source), UNPROVED), (source, UNPROVED_ML):
                    for n, line in enumerate(text.split("\n"), 1):
                        if words.search(line): sys.exit(f"{f}:{n}: {line.strip()}")

def main():
    check_sources()
    args = [a for a in sys.argv[1:] if a not in ("--short", "--check")]
    parts = PARTS[:3] if "--short" in sys.argv else PARTS
    out = ["# The statements to read", "",
           "Written by `tools/trusted_statements.py` from the theories. Proofs and auxiliary notions are left out; "
           "each theory has explanations that are not repeated here.", ""]
    count = 0
    for number, (title, note, theories) in enumerate(parts, 1):
        out += [f"## {number}. {title}", ""] + ([note, ""] if note else [])
        for theory, names in theories:
            out += [f"### `{theory}.thy`", "", "```isabelle"]
            texts = [statement(theory, n) for n in names.split()]
            count += len(texts)
            out += ["\n\n".join(texts), "```", ""]
    text = "\n".join(out)
    if "--check" in sys.argv: return
    if args:
        open(args[0], "w").write(text)
        print(f"{count} statements, {len(text.splitlines())} lines")
    else: print(text)

main()
