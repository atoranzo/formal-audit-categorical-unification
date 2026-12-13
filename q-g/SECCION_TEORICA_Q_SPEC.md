# Sección teórica: la especificación Q_spec y sus resultados formales

**Estado.** Redactada el 13 de diciembre de 2026 por un asistente de IA (Perplexity), por delegación del autor, sin revisión del autor ni de terceros. No modifica el manuscrito. Q_spec es una especificación nueva y no la Q original.

## 1. Objetos
Un sistema de Q_G es (E, P, A) con E y P definidas positivas y P = A P Aᵀ + E (`GSys`). El isomorfismo es la permutación de unidades (D4). Los observables son la covarianza P y la covarianza con retardo 1, A P (`GSys.lagCov`). El soporte de A define un grafo (`supportGraph`), κ(x) es su número de componentes conexas y ψ_κ(x) = 1/κ(x) (D12).

## 2. Decisiones de especificación
D_0: episodios de adultos humanos despiertos, con PCI por encima de un umbral fijado antes de mirar datos, y pacientes de cerebro dividido como control positivo. γ: grano intrínseco, unidades = canales registrados (n >= 2), dinámica autorregresiva de primer orden estacionaria. Φ_Q := |J|/(1+|J|) − κ (D14). R_cm: pares que superan el cross-matching con el estimador de punto medio. R_op = vacío (solo relaciones estructurales, ver `DECISIONES_Q_ORIGINAL.md`). Regla de observables (A14-U): el grado observado es ψ_κ(κ̂), con κ̂ el número de componentes de R_cm.

## 3. Resultados (Lean, `QGMain.lean`: `Qspec_main`)
1. **Identificabilidad.** Si P y A P coinciden, entonces A coincide, y con él κ y ψ_κ (`A_eq_of_obs`, `psiK_eq_of_obs`). Prueba: A = (A P) P⁻¹ porque P es invertible.
2. **Insuficiencia de J y de P.** Con n = 3 hay sistemas con el mismo J y distinto κ (`J_not_determines_kappa`). Con n = 2 hay sistemas con la misma P y distinto κ (`zeroLag_not_determines_kappa`).
3. **A9–U para ψ_κ.** Con Φ_spec, S_u y la cláusula de orden B se cumplen (`GSys.A9U`). Prueba: |J|/(1+|J|) está en [0,1), luego Φ_spec ∈ [−κ, −κ+1); la igualdad fuerza el mismo κ y la desigualdad estricta fuerza κ_y ≤ κ_x, y 1/κ es decreciente.
4. **Admisibilidad y cómputo desde observables.** Φ_spec respeta D4 (`PhiSpec_respects_iso`) y se calcula desde (P, A P) (`PhiSpec_of_obs`).
5. **No trivialidad.** ψ_κ no es constante (`psiK_nonconstant`).

## 4. Qué no se prueba
- El puente D12 (unidad de experiencia = componente conexa) es una estipulación.
- S_u y B se cumplen por construcción de la banda (forma SEG): no aportan evidencia sobre la experiencia.
- La Q original sigue abierta: el manuscrito prueba que, con Φ_Q continuo, S_u no se deduce de la invariancia organizacional ni de la supervivencia local.
- La invarianza bajo recodificaciones locales no está formalizada.

## 5. Predicción y criterio
Para cada sujeto, κ calculado desde las señales (estimación de A por mínimos cuadrados, con soporte significativo al 0,05 con Bonferroni) y κ̂ desde R_cm son dos mediciones independientes. Criterio fijado antes de abrir datos (`PREREGISTRO_UMBRALES.json`): test binomial exacto unilateral (alfa 0,05, H0: acuerdo <= 0,70) sobre los sujetos informativos (κ > 1 en algún canal), con al menos 16 de ellos; κ de Cohen >= 0,60 como criterio secundario. Los valores iniciales (0,90 y 8 sujetos) se retiraron antes de cualquier dato porque con 8 sujetos ningún test exacto puede rechazar H0. En adultos sanos ambos canales darán κ = 1 y el acuerdo sería trivial, por lo que el criterio solo tiene fuerza con cerebro dividido o manipulaciones. Autotest en simulación (`analisis_final.py --selftest`, 60 sujetos, una semilla): con puente verdadero, 39 acuerdos de 40 informativos (p exacto 1,2e-5, cumple); con puente falso, 7 de 50 (no cumple).

## 6. Límites
Se necesitan sujetos reales, aprobación ética y un canal calibrado contra una verdad independiente, que no existe. La revisión humana independiente no se ha hecho.
