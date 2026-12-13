# Cierre de Q_min (v3-v5)

**Estado:** NO REALIZABLE. No se abrieron las senales informativas.

- v3: no concluyente (0 de 13 aristas testables).
- v4: 0 de 52 estados de calibracion certificados (pmax 4, 8, 12).
- v5 (FGLS): validacion sintetica no superada por 0.5-2 puntos (declarado antes del analisis); 0 de 52 estados certificados.
- Diagnosticos exploratorios (6 estados): el rechazo aparece con OLS y con FGLS (cocientes 1.84-8.69), no es un artefacto del estimador. Se descartan colas pesadas y varianza entre epocas como causa principal. Queda estructura de autocorrelacion en retardos 8-10 que un VAR gaussiano de orden <= 12 no absorbe.

**Alcance:** el resultado dice que la clase VAR gaussiana con este certificado no describe estas senales a 25 Hz. No dice nada a favor ni en contra de la teoria.

**Reapertura:** solo con una calibracion independiente (datos nuevos) y una clase de modelo declarada antes de verla. Las senales informativas permanecen sin abrir.
