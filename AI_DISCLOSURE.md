# AI disclosure

The programs, the Lean files and this text were written by AI assistants working on the depositor's instructions, on 30 and 31 December
2026. The depositor asked for problems of this kind to be looked for, decided that the Lean proof should be made, and directed the work.

- Claude (Anthropic) found the problem in the OEIS, ran the first search, and wrote `code/search.cpp`, `code/check_words.py`, the Lean proof
  and the texts.
- The result was reviewed by two further AI agents, a second Claude model (Fable) and GPT-6.3 Astra (OpenAI). Each wrote its own search
  program and found no word of length 23. The program of the first is included as `code/setcover.cpp`.
- The same two agents reviewed the Lean files. They checked whether the statement says what is meant and what the proof trusts, and
  confirmed that deliberately changed versions fail to compile. Neither found an error. After these reviews only comments, the build script
  and the place where the axioms are printed were changed.
- A literature search by an AI agent on 31 December 2026, after the proof was finished, found that the value r(7) = 24 had been published in
  November 2026 by others. README.md credits that work. Nothing was taken from it.
- No human has reviewed the proof or the programs line by line. Independent checks and corrections are welcome.
