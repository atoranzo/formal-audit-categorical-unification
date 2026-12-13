# Propuestas para la componente fenomenológica de Q (u)

**Estado.** Redactado el 13 de diciembre de 2026 por un asistente de IA (Perplexity), por delegación del autor, sin revisión del autor ni de terceros. Son propuestas de especificación, no resultados. El manuscrito v5.2.5 no las adopta, y este documento no modifica el manuscrito ni el archivo verificado de la versión 1.3. Las decisiones sobre ψ, Φ_Q, D_0 y γ son del autor.

## 1. Propuesta de ψ: ψ_kappa = 1/kappa

Sea (E, H) una estructura de coexperiencia y P el conjunto de aspectos presentes. kappa(H) es el mínimo número de miembros de H cuya unión es P (el número de unidades de experiencia). ψ_kappa(H) = 1/kappa(H) si P no es vacío, y 0 si P es vacío (realización no consciente).

Propiedades, comprobadas en papel y no formalizadas:

- UT implica kappa = 1 y ψ = 1: se cumple N con cualquier número de aspectos.
- Todo consciente tiene ψ >= 1/|P| > 0: se cumple el ancla de ausencia.
- Es invariante por correspondencias de aspectos, porque kappa solo usa teoría de conjuntos.
- Más coexperiencia (H dentro de H') nunca baja ψ.
- Depende solo de H, no de los aspectos ausentes (B_psi^pres).
- Una estructura con dos unidades disjuntas (caso split-brain en el sentido de Schechter) da 1/2.

Límites. No se defiende 1/kappa frente a otras funciones decrecientes de kappa. Escalarizar un recuento de unidades es una lectura que el manuscrito discute: contar unidades cambia el significado de u cuando se aplica por portador, y Mendola sostiene que las formas de unidad no se ordenan en una sola escala. S_u con ψ_kappa exige, por la condición (ii) de SEG, que Φ_Q determine kappa. J no puede hacerlo: vale 0 en todos los sistemas desacoplados y no separa kappa = 2 de kappa = 3 (n >= 3). Para usar ψ_kappa, Φ_Q tendría que detectar el número de unidades, y Q no especifica un Φ_Q que lo haga.

## 2. Propuesta de canal de observación: co-introspección por pares

Idea: estimar la coexperiencia entre dos aspectos por la capacidad de compararlos o combinarlos a través de un único canal de respuesta. Un par desunificado no puede co-introspectarse, y la evidencia en tercera persona para eso es, por ejemplo, una prueba de cross-matching.

Pasos:

1. Delimitar D_cons con un marcador de capacidad (PCI es candidato; mide nivel, no contenido).
2. Para cada par de aspectos (a, b) presentados a la vez, una tarea de comparación o combinación por un único canal. La puntuación C_ab es la precisión por encima de un control de pares dentro de la misma vía.
3. Umbralizar C_ab con bootstrap, cerrar hacia abajo para obtener H, y calcular kappa y ψ_kappa.
4. Control positivo: sujetos split-brain, que responden de forma disociada según el hemicampo. Son muy escasos.
5. Validación sintética previa: simular estructuras con kappa conocido, ruido y número de ensayos, y exigir recuperación de kappa con umbrales fijados antes de cualquier dato real.

Precisión sobre la tarea. La medida es el cross-matching (juicio de igual o distinto entre dos estímulos, con ensayos dentro de un mismo campo como control y ensayos entre campos como prueba). No debe usarse el cross-responding: en sujetos split-brain se recupera con el tiempo sin que se recupere el cross-matching, y una respuesta cruzada puede explicarse por integración motora sin unidad de experiencia (Schechter, 2025, `Action unity of consciousness`).

Límites que no se pueden quitar:

- Hay que distinguir unidad de agencia y unidad de experiencia: la conducta unificada no establece que la experiencia lo sea. Este canal mide co-informe, un proxy operativo, no la componente fenomenológica.
- Falta una verdad independiente contra la que calibrar el canal. Es el hueco de A14-U.
- Los datos con humanos requieren aprobación ética.
- Esto no reabre Q_min v5 ni la etapa 1 (`NO REALIZABLE`). Reabrirlas exige datos nuevos, clase de modelo declarada previamente y validación sintética.

## Fuentes consultadas

- Schechter y Bayne (2021), distinción entre unidad basada en agencia y basada en experiencia: https://pubmed.ncbi.nlm.nih.gov/34371067/
- PCI como marcador de nivel y no de contenido (Neuroscience of Consciousness, 2023): https://academic.oup.com/nc/article/2023/1/niad016/7202202
- Cross-matching como evidencia en tercera persona de desunidad introspectiva: https://philosophymindscience.org/index.php/phimisci/article/view/11812/12129
- Experimentos split-brain con respuestas disociadas por mano: https://source.washu.edu/2018/05/splitting-the-difference-one-person-two-minds/

## 3. Validación sintética del canal (13 de diciembre de 2026)

Script y tabla: `q-g/validacion_canal_sintetica.py`. Simulación de la co-introspección por pares con 6 aspectos, kappa en {1, 2, 3}, T ensayos por par, acierto p_hi dentro de la misma unidad y 0,5 más una fuga entre unidades distintas, con Bonferroni al 0,05 y 2000 repeticiones por condición. Dos estimadores: E1 (contraste frente al azar) y E2 (contraste frente al punto medio entre el azar y el acierto de un control).

Criterio fijado antes de mirar los resultados: recuperar kappa con al menos 90 % de acierto para los tres valores de kappa a la vez. Lo cumplen 7 de 72 condiciones. E1 solo sin fuga (con p_hi >= 0,75 y T = 160, o p_hi = 0,85 y T >= 40) y se hunde con fuga (con p_hi = 0,75 y T = 160, el acierto de kappa = 3 baja de 0,96 a 0,45 con fuga 0,05 y a 0,00 con fuga 0,10). E2 resiste la fuga hasta 0,10 pero solo cumple con p_hi = 0,85 y T = 160. Con p_hi = 0,65 ninguna condición pasa.

Condiciones mínimas del canal que se desprenden: acierto dentro de la unidad de al menos 0,85, unos 160 ensayos por par y estimador de punto medio salvo que se haya verificado fuga nula. La simulación supone unidad transitiva, ensayos independientes, fuga constante y control medido con ruido. No valida nada contra una verdad independiente.
