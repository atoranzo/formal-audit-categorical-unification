# Registro previo: contraste del puente BR de Q_spec

**Estado.** Texto preparado el 13 de diciembre de 2026 por un asistente de IA (Perplexity), por delegación del autor, sin revisión del autor ni de terceros. No está registrado: el registro público y la marca de tiempo requieren la cuenta del autor. Ningún dato humano se ha recogido ni analizado.

## Hipótesis
BR: el número de unidades de experiencia de un sujeto es el número de componentes conexas del soporte causal de su dinámica. Predicción: el kappa estimado desde las señales (autorregresivo de primer orden, soporte significativo al 0,05 con Bonferroni) coincide con el kappa_hat estimado desde el cross-matching por pares (estimador de punto medio, al menos 160 ensayos por par, acierto de control de al menos 0,85).

## Diseño y población
Adultos humanos despiertos con episodio declarado y PCI por encima de un umbral fijado antes de mirar datos. Se necesitan sujetos informativos (kappa > 1 en algún canal), por ejemplo pacientes de cerebro dividido o manipulaciones; sin ellos el resultado es no informativo. Requiere aprobación ética.

## Análisis
Script `q-g/analisis_final.py`, sha256 `7db3759d27ec0338938a91f16082e16ba5604b44fb7b74591bff7df29417c3c0`. Criterio primario: test binomial exacto unilateral (alfa 0,05, H0: acuerdo <= 0,70) sobre los sujetos informativos, con al menos 16 de ellos. Criterio secundario: kappa de Cohen >= 0,60. Potencia del primario si el acuerdo real es 0,95: 0,81 con 16 sujetos, 0,93 con 20.

## Reglas
Se publican todos los resultados, favorables o no. Cualquier desviación del plan se declara y se justifica. Un resultado favorable no demuestra BR ni Q.

## Límites
Falsadores no excluidos: un impulsor común sin enlaces causales entre unidades y el acoplamiento débil. Falta una verdad independiente contra la que calibrar el canal conductual. El análisis, el script, las decisiones de especificación y este texto fueron redactados por un asistente de IA sin revisión humana independiente.
