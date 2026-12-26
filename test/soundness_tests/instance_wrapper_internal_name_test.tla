---- MODULE instance_wrapper_internal_name_test ----

\* `$EnabledWrapper` is the internal name of an ENABLED that an INSTANCE has
\* produced. It is not an operator of the language: both parsers refuse it.
\* The theorem would be the false `ENABLED (x' = x) <=> ENABLED FALSE`.

VARIABLE x

THEOREM $EnabledWrapper(LAMBDA v : v = x) <=> $EnabledWrapper(LAMBDA v : FALSE)
OBVIOUS

=====================================================
result: 3
stderr: line 9, character 10
stderr: Unexpected identifier EnabledWrapper
sany-rejects: at line 9, column 10 and token
