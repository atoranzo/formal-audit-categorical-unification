# Paquete para revisión humana independiente de Q_G

**Estado.** Preparado el 13 de diciembre de 2026 por un asistente de IA (Perplexity), por delegación del autor. No es una revisión. Todo lo de `q-g/` y `lean-mathlib` añadido el 12 y 13 de diciembre de 2026 fue redactado por un asistente de IA y no ha sido revisado por el autor ni por terceros.

## 1. Comprobación mecánica

- `bash lean-mathlib/verify_qg.sh`: compila los 36 módulos de Q_G, rechaza `sorry`, `admit`, `native_decide`, `axiom`, `opaque`, `unsafe` y similares, exige `#print axioms` en cada módulo y compara la salida con `lean-mathlib/expected/salida_*.txt` (solo `propext`, `Classical.choice`, `Quot.sound`).
- `bash verify_all.sh`: archivo v1.3 (148 ficheros de `SHA256SUMS`: los 121 del archivo v1.3 y los 27 de los módulos `QGRecode*`, `QGPredict`, `QGStation`, `QGKmin`, `QGBlock` y `QGStatBlock` con sus salidas esperadas, más el borrador de protocolo). `q-g/` y el resto de módulos de Q_G no están en `SHA256SUMS`.

## 2. Qué debe confirmar un revisor leyendo las definiciones

El Lean prueba lo que dice, no que lo que dice sea lo que se quería. Conviene leer con ojo crítico:

- `GSys` (D1, D5), `J` y `Jcut` (ínfimo sobre bipartición y sobre B), `supportGraph`, `GSys.Iso` (D4).
- `GSys.u` (D9), `GSys.coexp` y `coexpPsi` (D10), `GSys.ug` (D11), `GSys.kappa` y `GSys.psiK` (D12).
- Dominio de Q_G: n >= 2. Algunos lemas de Lean se enuncian con hipótesis más débiles (por ejemplo `GSys.kappa_eq_one_iff`, con `0 < n`), pero nada se afirma para n = 0 ni n = 1. En n = 0, `kappa` vale 0 y `psiK` vale 1/0 = 0 por la convención de división de Lean, un artefacto sin significado.

## 3. Estipulaciones, no resultados

- D2: Phi_Q^G := J. D3: monotonía por intervención. D9 a D12 y las propuestas de `PROPUESTAS_Q_ORIGINAL.md`.
- D9 es el caso degenerado (indicador de presencia). D11 es J reparametrizado: S_u y B son triviales por construcción. D12 incluye kappa en el descriptor: el mismo círculo.

## 4. Huecos conocidos

- J no se ha mostrado en Lean con dos valores distintos sobre sistemas conexos (el manuscrito lo da con SymPy en F_0).
- La equivalencia entre kappa y el número de cobertura de la familia de coexperiencia está en papel.
- Nada de Q_G se traslada a Q. S_u para la componente fenomenológica de Q sigue abierta; no hay canal calibrado.

## 5. Qué podría refutar el trabajo

- Un fallo de adecuación entre una definición Lean y su lectura (sección 2).
- Que el puente conectividad-coexperiencia (D10) no sea defendible incluso como modelo de juguete.
- Que `verify_qg.sh` pase con un módulo que no formaliza lo que su nota dice.
