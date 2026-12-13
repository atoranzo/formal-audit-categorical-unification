# Decisiones D1-D8 para el fragmento gaussiano Q_G

**Estado.** Redactado por un asistente de IA (Perplexity) el 12 de diciembre de 2026, a petición del autor, que adopta D1-D8 tal cual. No ha sido revisado por el autor ni por terceros. `Decisions.lean` no se ha compilado todavía. Estos ficheros no están en `SHA256SUMS`, viven en la rama `q-g-decisions` y no forman parte del archivo verificado de la versión 1.3. Las etiquetas [L], [M], [A], [S] y [N] del README no les aplican.

## Alcance

Las decisiones definen un fragmento, llamado Q_G (fragmento gaussiano de Q). No cumplen ninguna obligación de Q: S_c, S_q, S_u, S_tau, S_sigma, la cláusula de orden B_<, F, O y la admisibilidad conjunta siguen abiertas para la Q original (manuscrito v5.2.5, l. 12632-12635). Un resultado sobre Q_G no se traslada a Q. Restringir el dominio es una de las cinco jugadas que el paper identifica al intentar cerrar S_u; aquí se declara como restricción y no como cierre.

## Decisiones

| # | Pendiente | Decisión para Q_G |
|---|---|---|
| D1 | Dominio D_0 | Sistemas lineales gaussianos estacionarios de n >= 2 unidades: matriz de acoplamiento A, ruido E definido positivo y covarianza estacionaria P definida positiva con P = A P Aᵀ + E (forma de Lyapunov, como en `GSys`), con ventana Delta declarada. |
| D2 | Phi_Q y grano gamma | Phi_Q^G := J, el funcional gaussiano de integración geométrica del archivo. El grano gamma es el de las unidades observadas. Es una estipulación, no una derivación: el paper dice que usar J en lugar de Phi_Q no está justificado. |
| D3 | Comparación del grado | Grado en un orden total. En lugar de S_u estricta se adopta la monotonía por intervención (Teorema 51, `FrontierReal.lean`) como cláusula de orden. |
| D4 | ~_Delta | Isomorfismo por permutación de unidades: A' = P A P^T y Sigma' = P Sigma P^T. Se define sin usar J. |
| D5 | E_adm | Forma de Lyapunov: E y P definidas positivas y P = A P Aᵀ + E. La condición de radio espectral de A < 1 no se usa en la definición; su equivalencia con la forma de Lyapunov está demostrada en Lean (`lyapunov_iff_spectrum`, para n >= 1 y E definida positiva). Se justifica por la dinámica, no por el puente que se quiere obtener. |
| D6 | No vacuidad | Testigo explícito de 2 unidades acopladas: A = [[1/2, 1/4], [1/4, 1/2]] (autovalores 3/4 y 1/4) y Sigma = I. Su soporte es conexo. La prueba en Lean de que cumple D1 y D5 está en `QGWitness.lean` (`witness`, `GSys_nonempty`). |
| D7 | R_op y funtor inducido | Fuera de alcance de Q_G. Solo el grupoide de isomorfismos de D4. |
| D8 | UT, B_psi^pres, N, CP | No se adoptan. El manuscrito tampoco adopta N ni el ancla de ausencia, y Q_G no las necesita. |

## Lo que no se decide

- A14-U: su contenido no está disponible (manuscrito l. 1689, 1973-1974).
- La suficiencia a nivel de procesos y el requisito de la unión ker b contenido en la relacion de equivalencia: el manuscrito no aporta los objetos originales que exigen (l. 10308-10313).
- La adecuación física de ~_Delta y de E_adm, que no es una propiedad de mapas dados.

## Qué queda demostrable con D1-D6

- `Decisions.lean` demuestra, sin Mathlib y con valores en un tipo arbitrario, que el isomorfismo por permutación es una relación de equivalencia y que cualquier descriptor invariante por permutaciones respeta ese isomorfismo (`Admissible`).
- La invarianza de J por permutaciones (`GSys.J_respects_iso`) y el testigo de D6 con números reales (`witness`) están demostrados en `lean-mathlib`; ver las actualizaciones del 13 de diciembre.
- S_u para J en Q_G sigue siendo una pregunta abierta, no un resultado. Su cierre exigiría una de las cinco jugadas del paper.

## Contraste empírico posible (borrador, no preregistrado)

Ajustar un VAR a los cuatro ROIs por época, calcular J y predecir que, dentro de cada sujeto, J es mayor en experiencia con contenido que sin experiencia. Se aplica lo aprendido en H2: centrar por sujeto, fijar el análisis antes de calcular y declarar que J calculado por optimización local es una cota superior. Un resultado positivo apoyaría a J como proxy; no apoyaría a Q.

## Cómo comprobar el fichero Lean

```bash
cd q-g
lean Decisions.lean   # Lean 4.24.0, sin Mathlib
```

## Actualización del 13 de diciembre de 2026

**Estado.** Redactada por un asistente de IA (Perplexity), por delegación del autor, sin revisión del autor ni de terceros. Los módulos viven ahora en `main`, fuera de `SHA256SUMS` y de `verify_mathlib.sh`; se comprueban con `lean-mathlib/verify_qg.sh` (seis módulos, sin `sorry`, solo `propext`, `Classical.choice` y `Quot.sound`). `Decisions.lean` sigue sin compilar.

**Demostrado en Lean (lean-mathlib/QAuditAnalytic).**

- `J_submatrix`, `GSys.J_respects_iso`: J es invariante por permutación de unidades (D4) sobre el dominio de D1 y D5.
- `GSys_nonempty`, `witness_J_pos`: existe un sistema de dos unidades en el dominio y su J es positiva (D6).
- `gsys_frontier`, `relabel_IM_all`: el teorema 51 especializado a `GSys` con `Φ = J`; los reetiquetados no imponen restricción.
- `deff_not_IM`: con `Φ = J` y la clase `FixedNoise` (deformar acoplamientos con el ruido fijo), el grado `d_eff` no cumple IM. Contraejemplo de dos unidades: de `J = 0` y `d_eff = 2` a `J > 0` y `d_eff = 242/137`.

**Decisión D2 mantenida.** `Φ_Q^G := J`. El par `(J, d_eff)` de la especificación de Q_min no se ordena por intervención bajo `FixedNoise`; `d_eff` queda como descriptor secundario. Es un límite del descriptor bajo una clase declarada, no un resultado sobre Q. Q_min v5 sigue cerrado como `NO REALIZABLE` y no se modifica.

**Salvedades.**

- D5 se formaliza como forma de Lyapunov (E y P definidas positivas, P = A P Aᵀ + E), no como radio espectral menor que 1; su equivalencia se demostró después (`lyapunov_iff_spectrum`).
- S_u para J en Q_G sigue abierta; nada de lo anterior la cierra.
- Un resultado sobre Q_G no se traslada a Q.

## Actualización posterior del 13 de diciembre de 2026

**Estado.** Redactada por un asistente de IA (Perplexity), por delegación del autor, sin revisión del autor ni de terceros.

**Demostrado en Lean** (`lean-mathlib/QAuditAnalytic/QGTensor.lean`, `verify_qg.sh`, siete módulos, solo `propext`, `Classical.choice` y `Quot.sound`).

- `J_eq_zero_of_noCross`: si una bipartición no tiene ningún coeficiente de `A` cruzándola, entonces `J = 0`.
- `J_tensor_eq_zero`: si `A` es la suma directa de dos bloques no vacíos, `J = 0`, para cualquier `E` y `P` definidas positivas.

**Alcance.** Es un resultado sobre `J` y la estructura por bloques de `A`. No dice nada sobre Q ni cierra S_u para J. La no monoidalidad de J hacia el monoide aditivo es un enunciado categórico (sección 3 del artículo) que sigue en papel.

**Decisión aplicada.** D5 se define por la forma de Lyapunov y no por el radio espectral, porque es lo que formaliza `GSys`. D1 y D5 se corrigieron en este fichero en consecuencia.

## Estabilidad: forma de Lyapunov implica radio espectral < 1 (13 de diciembre de 2026)

**Estado.** Redactada por un asistente de IA (Perplexity), por delegación del autor, sin revisión del autor ni de terceros.

**Demostrado en Lean** (`lean-mathlib/QAuditAnalytic/QGStable.lean`, ocho módulos en `verify_qg.sh`, solo `propext`, `Classical.choice` y `Quot.sound`).

- `stable_of_lyapunov`: si E y P son definidas positivas y P = A P Aᵀ + E, todo autovalor complejo de Aᵀ tiene módulo menor que 1. Se enuncia en reales: Aᵀx = a·x − b·y y Aᵀy = b·x + a·y, con x o y no nulo, implican a² + b² < 1.
- `GSys.eigen_lt_one`: el mismo enunciado para todo sistema de Q_G.

**No está formalizado.** Que A y Aᵀ tienen el mismo espectro, y la dirección contraria (radio espectral menor que 1 y E definida positiva implican que existe P definida positiva con P = A P Aᵀ + E). Nada de lo demostrado depende de ellas, porque `GSys` parte de P. La forma de Lyapunov de D1 y D5 es, por tanto, al menos tan restrictiva como la condición de radio espectral.

## Estabilidad: radio espectral < 1 implica existencia de P (13 de diciembre de 2026)

**Estado.** Redactada por un asistente de IA (Perplexity), por delegación del autor, sin revisión del autor ni de terceros.

**Demostrado en Lean** (`QGLyapunov.lean` a `QGLyapunov4.lean`, doce módulos en `verify_qg.sh`, solo `propext`, `Classical.choice` y `Quot.sound`).

- `exists_lyapunov_of_spectrum`: para n ≥ 1, E definida positiva y todo autovalor complejo de A con módulo menor que 1 (espectro de la complexificación `(algebraMap ℝ ℂ).mapMatrix A`), existe P definida positiva con P = A P Aᵀ + E.
- Pasos intermedios: `lyapPartial_succ` y `lyapPartial_quad_ge` (sumas parciales de ∑ A^k E (Aᵀ)^k), `exists_lyapunov_of_summable` (la suma de la serie resuelve la ecuación y es definida positiva), `summable_of_geom_bound` (decaimiento geométrico de las entradas de A^k implica sumabilidad) y `geom_bound_of_spectrum` (fórmula de Gelfand de Mathlib).

**Alcance.** `stable_of_lyapunov` concluye sobre los autovalores de Aᵀ, y esta dirección parte de los de A. La equivalencia completa entre forma de Lyapunov y radio espectral menor que 1 requiere además que A y Aᵀ tengan el mismo espectro, que no está formalizado. El caso n = 0 queda fuera (el enunciado exige n ≥ 1; Q_G trabaja con n ≥ 2).

## Estabilidad: equivalencia entre forma de Lyapunov y radio espectral (13 de diciembre de 2026)

**Estado.** Redactada por un asistente de IA (Perplexity), por delegación del autor, sin revisión del autor ni de terceros. Sustituye el apartado «No está formalizado» de la entrada anterior sobre `QGStable`.

**Demostrado en Lean** (`QGLyapunov5.lean` y `QGLyapunov6.lean`, catorce módulos en `verify_qg.sh`, solo `propext`, `Classical.choice` y `Quot.sound`).

- `spectrum_transpose`: una matriz compleja y su traspuesta tienen el mismo espectro.
- `spectrum_lt_one_of_lyapunov`: si E y P son definidas positivas y P = A P Aᵀ + E, todo μ del espectro de la complexificación de Aᵀ cumple ‖μ‖ < 1. Se apoya en un autovector complejo no nulo (`exists_eigvec_of_mem_spectrum`) y en `stable_of_lyapunov`.
- `lyapunov_iff_spectrum`: para n ≥ 1 y E definida positiva, existe P definida positiva con P = A P Aᵀ + E si y solo si todo autovalor complejo de A tiene módulo menor que 1.

**Consecuencia.** La forma de Lyapunov de D1 y D5 es equivalente a la condición de radio espectral menor que 1, no solo más restrictiva. Esto no cambia ninguna decisión de Q_G.

**Alcance.** El enunciado exige n ≥ 1 y E definida positiva (Q_G trabaja con n ≥ 2 y ruido definido positivo). La hipótesis espectral se formula sobre la complexificación `(algebraMap ℝ ℂ).mapMatrix A`.

## S_u y J en Q_G: lo que la admisibilidad no fuerza (13 de diciembre de 2026)

**Estado.** Redactada por un asistente de IA (Perplexity), por delegación del autor, sin revisión del autor ni de terceros.

**S_u sigue abierta.** S_u exige que Φ_Q(s) = Φ_Q(t) implique u(s) = u(t), donde u es la componente fenomenológica de unidad. Q_G no define u sobre `GSys`, así que S_u para J no tiene enunciado en Q_G hasta que se declare un u. Declararlo sería una estipulación, no un resultado.

**Demostrado en Lean** (`lean-mathlib/QAuditAnalytic/QGSu.lean`, quince módulos en `verify_qg.sh`, solo `propext`, `Classical.choice` y `Quot.sound`).

- `GSys.iso_refl`, `GSys.iso_symm`, `GSys.iso_trans`: el isomorfismo por permutación de D4 es una relación de equivalencia sobre `GSys n`.
- `dsys` y `dsys_J`: los sistemas desacoplados de dos unidades con A = diag(a, b), P = 1 y E = 1 - A Aᵀ pertenecen al dominio de D1 y D5 y tienen J = 0.
- `J_ker_ne_iso`: existen dos sistemas de Q_G con el mismo J que no son isomorfos por permutación (A = diag(1/2, 1/2) y A' = diag(1/2, 1/4)). El núcleo de J es estrictamente mayor que el isomorfismo.
- `Su_not_forced_by_iso`: existe un u constante en las clases de isomorfismo con J igual y u distinto en ese par. Por tanto, la admisibilidad y la invarianza por isomorfismo no implican S_u en Q_G.

**Alcance.** Es la especialización a Q_G del teorema de cobertura relacional del artículo (demostración en papel). No cierra ni refuta S_u, no dice nada a favor ni en contra de Q, y no se traslada a Q. Sin un u declarado, la pregunta sigue abierta.

## D9: grado de unidad estructural u para Q_G (13 de diciembre de 2026)

**Estado.** Redactada por un asistente de IA (Perplexity), por delegación del autor, sin revisión del autor ni de terceros. Es una estipulación adoptada para poder enunciar S_u en Q_G, no una derivación.

**Decisión D9.** Para un sistema x de Q_G, u(x) = 1 si el grafo de soporte fuera de la diagonal de A es conexo y u(x) = 0 en caso contrario. Es un grado binario definido solo a partir de A. No es la componente fenomenológica u de Q, que el manuscrito define con significado fenomenológico y no a partir de entradas físicas.

**Demostrado en Lean** (`lean-mathlib/QAuditAnalytic/QGUnity.lean`, dieciséis módulos en `verify_qg.sh`, solo `propext`, `Classical.choice` y `Quot.sound`). Todos los enunciados exigen n ≥ 2.

- `GSys.u_eq_step`: u vale 1 si J > 0 y 0 en caso contrario. Es el Lema J (`lemmaJ_stationary`) reescrito.
- `GSys.Su`: J(x) = J(y) implica u(x) = u(y). Es S_u para J con este u.
- `GSys.B`: J(x) < J(y) implica u(x) ≤ u(y). Es la cláusula de orden B.
- `GSys.u_factors`: existe una función h monótona con u = h ∘ J, la forma A9-U.
- `GSys.u_respects_iso`: u es invariante por el isomorfismo de D4.
- `u_not_constant`: u toma los dos valores en Q_G (el testigo conexo da 1, un sistema desacoplado da 0).

**Alcance y límites.**

- Como u = h ∘ J por construcción, S_u y B se deducen del Lema J. No son evidencia en ningún sentido. El artículo señala que un observable que es función de Φ_Q es constante en las fibras de Φ_Q, por lo que no puede someter S_u a prueba.
- Todo u que cumpla S_u para J es función de J, y J = 0 en todos los sistemas desacoplados. Por tanto ningún u compatible con S_u puede graduar cuánto está desacoplado un sistema.
- S_u para la componente fenomenológica de Q sigue abierta. Nada de esto se traslada a Q.

## D10: D9 dentro del marco de coexperiencia del manuscrito (13 de diciembre de 2026)

**Estado.** Redactada por un asistente de IA (Perplexity), por delegación del autor, sin revisión del autor ni de terceros. El puente entre conectividad causal y coexperiencia es una estipulación, no una derivación.

**Modelo.** Los aspectos son las unidades. La familia de coexperiencia de un sistema x es el conjunto de subconjuntos no vacíos de unidades que están en una misma componente conexa del grafo de soporte de A. Es cerrada hacia abajo y contiene todos los singletones, de modo que todos los aspectos están presentes. ψ es el indicador de coexperiencia total (el conjunto de todas las unidades pertenece a la familia).

**Demostrado en Lean** (`lean-mathlib/QAuditAnalytic/QGCoexp.lean`, diecisiete módulos en `verify_qg.sh`, solo `propext`, `Classical.choice` y `Quot.sound`).

- `GSys.coexp_downward`, `GSys.singleton_mem_coexp`: la familia es cerrada hacia abajo y contiene los singletones.
- `GSys.UT_iff_connected`: la tesis de unidad (todos los aspectos en una sola experiencia) vale exactamente cuando el soporte es conexo.
- `GSys.u_eq_psi`: el u de D9 es ψ aplicado a la familia de coexperiencia. Es la premisa B_ψ del manuscrito en este modelo.
- `GSys.UT_iff_J_pos`: para n >= 2, la tesis de unidad vale exactamente donde J > 0. Los sistemas desacoplados tienen varias unidades de experiencia en el sentido del manuscrito (dos unidades de Schechter), no una.
- `GSys.u_const_of_J_pos`: u es constante sobre los sistemas con J > 0.

**Límite declarado.** D9 es el caso degenerado que el manuscrito anticipa: el grado es el indicador de presencia de unidad total y no varía con el valor de J entre sistemas conectados. No gradúa la unidad. El resultado de constancia condicional del banco gaussiano (con IPS_K y S_J, u es constante en la familia de acoplamiento positivo) es la misma degeneración vista desde otro lado.

**Alcance.** La componente fenomenológica de Q sigue sin decidirse: ψ, las correspondencias de aspectos, Φ_Q, D_0 y γ son decisiones de especificación del autor. No hay canal de observación calibrado para u. Nada de esto se traslada a Q.

## D11: grado graduado u_g para Q_G (13 de diciembre de 2026)

**Estado.** Redactada por un asistente de IA (Perplexity), por delegación del autor, sin revisión del autor ni de terceros. Es una estipulación, no una derivación.

**Decisión D11.** u_g(x) = 1 - exp(-2 J(x)). Toma valores en [0, 1), es estrictamente creciente en J y vale 0 exactamente donde falla la tesis de unidad (J = 0, soporte desconectado).

**Por qué esta elección.** Todo u que cumpla S_u para J es función de J (`GSys.u_factors`). Con la coexperiencia de D10, todos los sistemas conexos tienen la misma familia (`GSys.coexp_of_connected`), de modo que ningún ψ aplicado a esa familia puede graduar entre sistemas conexos (`no_graded_psi_on_connected`). Un ψ que cuente componentes tampoco cumple S_u para J, porque J = 0 en todos los sistemas desacoplados (argumento en papel, no formalizado). La única opción graduada compatible con S_u es un reparametrizado monótono de J.

**Demostrado en Lean** (`lean-mathlib/QAuditAnalytic/QGGraded.lean`, dieciocho módulos en `verify_qg.sh`, solo `propext`, `Classical.choice` y `Quot.sound`). Los enunciados con J exigen n >= 2.

- `GSys.ug_nonneg`, `GSys.ug_lt_one`: 0 <= u_g < 1.
- `GSys.ug_pos_iff`, `GSys.UT_iff_ug_pos`: u_g > 0 equivale a J > 0 y a la tesis de unidad.
- `GSys.ug_lt_of_J_lt`, `GSys.ug_B`: u_g es estrictamente creciente en J, y la cláusula de orden B se cumple.
- `GSys.ug_Su`: S_u para J con u_g.
- `GSys.u_eq_ite_ug`: el u de D9 es el umbral u_g > 0.
- `GSys.coexp_of_connected`, `no_graded_psi_on_connected`: los sistemas conexos comparten familia de coexperiencia y ningún ψ sobre ella los distingue.

**Límites declarados.** u_g es J reparametrizado, así que S_u y B son triviales por construcción y no son evidencia. El manuscrito advierte que esto es S_u con otro nombre. No está formalizado en Lean que J tome dos valores distintos sobre sistemas conexos; el manuscrito lo da en el banco gaussiano F_0 (verificación exacta con SymPy). Nada de esto se traslada a Q.

## D12: número de unidades kappa y psi_kappa para Q_G (13 de diciembre de 2026)

**Estado.** Redactada por un asistente de IA (Perplexity), por delegación del autor, sin revisión del autor ni de terceros. Es una estipulación, no una derivación.

**Decisión D12.** kappa(x) es el número de componentes conexas del grafo de soporte de A, y psi_kappa(x) = 1/kappa(x). En el modelo D10 las componentes son las unidades de experiencia. Que kappa coincide con el número de cobertura de la familia de coexperiencia (el mínimo de miembros que cubren todas las unidades) está comprobado en papel y no formalizado.

**Demostrado en Lean** (`lean-mathlib/QAuditAnalytic/QGKappa.lean`, veintitrés módulos en `verify_qg.sh`, solo `propext`, `Classical.choice` y `Quot.sound`).

- `GSys.kappa_eq_one_iff`: kappa = 1 equivale a que el soporte sea conexo (n >= 1).
- `GSys.psiK_eq_of_kappa_eq`: un descriptor que determina kappa determina psi_kappa, de modo que S_u se cumple con Phi = (kappa, J).
- `J_not_determines_kappa`: con n = 3 hay dos sistemas con J = 0 y distinto kappa (tres unidades sin acoplamiento frente a dos acopladas y una aislada).
- `psiK_Su_fails_for_J`: por tanto S_u para psi_kappa no se cumple con Phi = J.

**Dominio.** n >= 2. Para n = 0, `kappa` vale 0 y `psiK` vale 1/0 = 0 por la convención de Lean, sin significado; no se afirma nada fuera de n >= 2.

**Alcance.** Un Phi_Q compatible con psi_kappa tiene que incluir kappa, y entonces S_u se cumple casi por construcción: es el mismo círculo que con D11. S_u para la componente fenomenológica de Q sigue abierta, y nada de esto se traslada a Q.

## D13: descriptor observable para psi_kappa en Q_G (13 de diciembre de 2026)

**Estado.** Redactada por un asistente de IA (Perplexity), por delegación del autor, sin revisión del autor ni de terceros. Es un resultado de identificabilidad, no una estipulación nueva.

**Resultado** (`lean-mathlib/QAuditAnalytic/QGObs.lean`). Con la covarianza con retardo 1, lagCov = A P, y P definida positiva, A = lagCov P^{-1}. Por tanto el par (P, lagCov) determina A, kappa y psi_kappa: S_u se cumple para psi_kappa con Phi_obs = (P, A P) (`GSys.psiK_eq_of_obs`). La covarianza simultánea sola no basta: con n = 2 existe un sistema desacoplado (kappa = 2) y otro acoplado (kappa = 1) con la misma P = 1 (`zeroLag_not_determines_kappa`).

**Alcance.** Phi_obs contiene toda la información de segundo orden (determina también E = P - A P A^T), de modo que S_u aquí es identificabilidad del modelo autorregresivo de primer orden, un hecho estadístico, no un resultado sobre la conciencia. La parte fenomenológica sigue siendo la estipulación D12 (unidad de experiencia = componente conexa). Nada de esto se traslada a Q, y S_u para la componente fenomenológica de Q sigue abierta.

## D14: Phi_Q de la especificación Q_spec (13 de diciembre de 2026)

**Estado.** Redactada por un asistente de IA (Perplexity), por delegación del autor, sin revisión del autor ni de terceros. Es una estipulación de especificación.

**Decisión D14.** PhiSpec(x) = |J|/(1+|J|) - kappa(x). Es real, admisible bajo la permutación de unidades (D4) y se calcula desde los observables (P, A P).

**Demostrado en Lean** (`lean-mathlib/QAuditAnalytic/QGSpec.lean`, solo `propext`, `Classical.choice` y `Quot.sound`): `GSys.PhiSpec_respects_iso`, `GSys.PhiSpec_of_obs`, y `GSys.A9U` (n >= 1): para psi_kappa se cumplen S_u y la cláusula de orden B con PhiSpec. `psiK_nonconstant` muestra que psi_kappa no es constante.

**Alcance.** PhiSpec contiene kappa en su parte entera, de modo que S_u y B se cumplen por construcción de la banda: es SEG con grupos por kappa. La prueba no aporta evidencia sobre la experiencia. Su contenido empírico está en el puente D12, contrastable comparando kappa calculado desde las señales con el estimado por el canal conductual. No se afirma nada sobre la Q original.

## D15: teorema principal de Q_spec (13 de diciembre de 2026)

`Qspec_main` (`lean-mathlib/QAuditAnalytic/QGMain.lean`) reúne en una conjunción A9–U para psi_kappa con PhiSpec, admisibilidad bajo D4, cómputo desde (P, A P), no trivialidad y la insuficiencia de J. Estado y alcance como en D14. Sección teórica: `q-g/SECCION_TEORICA_Q_SPEC.md`; umbrales: `q-g/PREREGISTRO_UMBRALES.json`.
