# Decisiones de especificación para una Q contrastable (Q_spec)

**Estado.** Redactado el 13 de diciembre de 2026 por un asistente de IA (Perplexity), por delegación del autor, sin revisión del autor ni de terceros. Esto es una especificación nueva, Q_spec, y no la Q original: el manuscrito v5.2.5 no se modifica y deja D_0, gamma y Phi_Q sin fijar. Nada de lo siguiente es un resultado sobre la Q original.

## Decisiones

1. **D_0.** Episodios de adultos humanos despiertos, con episodio declarado (ventana dentro de un presente especioso) y PCI por encima de un umbral fijado antes de mirar datos. Los pacientes de cerebro dividido forman el subconjunto de control positivo. Quedan fuera los sistemas artificiales y los no conscientes: el ancla de ausencia y la ley de umbral no se evalúan, y UT no se asume.
2. **gamma.** Grano intrínseco. Unidades = canales o parcelas registrados (n >= 2), con paso temporal fijo y dinámica autorregresiva de primer orden estacionaria con ruido y covarianza definidos positivos (clase `GSys`). El isomorfismo es la permutación de unidades (D4). No se afirma invarianza bajo recodificaciones locales; kappa sí es invariante por reescalado de unidades, pero esto no está formalizado.
3. **psi.** psi_kappa = 1/kappa (D12), con kappa el número de componentes conexas del soporte de A.
4. **Phi_Q.** PhiSpec = |J|/(1+|J|) - kappa (D14). Cada valor de kappa ocupa una banda de ancho 1, y las bandas con más unidades quedan más abajo. Dentro de la banda, J mide integración. Se calcula desde (P, A P), identificables con la covarianza con retardo 1 (D13).
5. **Relación operativa R_cm.** a R_cm b si el par (a, b) supera una prueba de cross-matching (no de cross-responding) con el estimador de punto medio, T >= 160 ensayos por par y acierto dentro de la unidad >= 0,85 (`q-g/validacion_canal_sintetica.py`). kappa_hat es el número de componentes de R_cm. No es `R_op` del manuscrito (preprint v5.2.6), que designa otra cosa: ver el punto 6.
6. **R_op.** En el preprint v5.2.6, `R_op` es el conjunto de relaciones adicionales entre caminos físicos, fijadas con independencia de la asignación experiencial, que se suman a la identidad y la composición para formar el cociente físico del descenso estricto. Decisión: `R_op = vacío` en Q_spec (solo relaciones estructurales), porque el manuscrito no aporta una lista justificada y advierte de que incluir las relaciones de trasplante identifica procesos con pasados distintos. No interviene en S_u ni en nada demostrado en Q_G, donde no se modelan flechas.

## Qué queda demostrado y qué no

- En Q_G, para psi_kappa y PhiSpec, S_u y B son teoremas de Lean (D14). Siguen la forma SEG: no aportan evidencia sobre la experiencia.
- El puente D12 (unidad de experiencia = componente conexa) es una estipulación, sin prueba.
- La Q original no se resuelve. Su S_u sigue abierta, y el manuscrito prueba que no se deduce de la invariancia organizacional ni de la supervivencia local con un Phi_Q continuo.

## Predicción contrastable

Para cada sujeto de D_0, el kappa calculado desde las señales (PhiSpec, vía P y A P) y el kappa_hat estimado con R_cm son dos mediciones independientes. La predicción es que coincidan. Si no coinciden de forma sistemática, el puente D12 falla en esa clase de modelo. El umbral de concordancia no está fijado y debe fijarse antes de mirar datos. Requiere aprobación ética y datos humanos; no hay calibración independiente.

## Cierre condicional para la Q original (13 de diciembre de 2026)

**Estado.** Redactado por un asistente de IA (Perplexity), por delegación del autor, sin revisión del autor ni de terceros. No es una demostración de Q.

`orig_A9U_of_band` (`lean-mathlib/QAuditAnalytic/QGOrig.lean`) prueba, para realizaciones, descriptor y grado abstractos, que S_u y la cláusula de orden B se siguen de dos premisas: H1, u = 1/kappa con kappa >= 1 (B_psi con psi_kappa), y H2, Phi segrega por número de unidades, Phi en [-kappa, -kappa+1) (condición (ii) de SEG). Es la forma de `seg_implies_Su` con B añadida: no aporta fuerza lógica nueva.

**Decisiones que solo puede tomar el autor.** (1) Adoptar psi_kappa como comparación del grado de la Q original (H1). (2) Seleccionar un Phi_Q físico, con su frontera, unidades, estado, dinámica y escala temporal, que segregue por número de unidades (H2). Esto exige un puente psicofísico que equipare el recuento de unidades de coexperiencia con una cantidad computable desde M_gamma(s), que no se puede demostrar y es la versión original de D12.
