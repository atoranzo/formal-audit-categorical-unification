
# Preregistro H2 (Framework Q)  --  borrador para fijar ANTES de ver los datos

## Alcance
H2 no contrasta B1 ni ninguna correspondencia fenomenologica de Q. Contrasta si dos medidas EEG
(complejidad de Lempel-Ziv y correlacion total entre ROIs) llevan informacion distinta sobre la
presencia de experiencia reportada. Es la parte empirica de la separacion F / integracion demostrada en Lean.

## Hipotesis
- H2a (validez del pipeline). LZc normalizada es mayor en epocas con experiencia que sin ella.
  Replica la literatura de complejidad y estado de consciencia; si falla, el pipeline no es valido.
- H2b (aporte incremental de la integracion). Anadir TC_ROI a un modelo con LZc y covariables espectrales
  mejora la AUC out-of-fold (validacion por sujeto) para predecir experiencia.
- H2c (sensibilidad a la normalizacion). Se repite H2b con LZc_phase (normalizada por sustitutos de fases
  aleatorias, que destruyen tambien la estructura entre canales). Si el aporte de TC_ROI desaparece, el
  aporte de H2b depende de la normalizacion y no puede atribuirse a la integracion como tal.

## Medidas
LZc = LZ76 multicanal (binarizacion por mediana, escaneo temporal) / media de LZ de versiones barajadas.
LZc_phase = LZ / media de LZ de sustitutos con fases aleatorias (control espectral).
TC_ROI = suma H(ROI_i) - H(conjunta), ROIs binarizados por mediana, con correccion de Miller-Madow y
resta del valor con barajado temporal independiente por ROI.

## Reglas de decision (fijadas a priori)
- H2a apoyada: direccion LZc(exp) > LZc(no exp), Wilcoxon pareado por sujeto p<0.05 y dz>=0.5.
- H2b apoyada: IC95% bootstrap por sujeto de DeltaAUC con limite inferior > 0.
- H2b refutada (TC redundante): limite superior del IC95% de DeltaAUC < 0.02 (margen de equivalencia).
- En otro caso: no concluyente (se reporta el IC).

## Controles
- Validacion cruzada agrupada por sujeto (nunca epocas del mismo sujeto en train y test).
- Covariables espectrales (delta, alfa relativas) en el modelo base.
- Sustitutos de fases aleatorias y barajado para normalizar LZ; barajado temporal para sesgo de TC.
- Misma duracion de epoca y numero de canales/ROIs en todas las condiciones.
- Reportar tambien LZc_phase como analisis de sensibilidad.

## Limites declarados
- LZ y TC son medidas de senal/EEG, no del modelo generativo; no estiman D_KL[q||p] del agente.
- Un aporte incremental de TC puede deberse a que corrige confusion en LZ; no prueba que TC sea la medida de unidad.
- La definicion de y (experiencia presente) depende del reporte y debe fijarse antes del analisis.

## Datos y definiciones (fijadas antes del analisis)
- Conjunto: DREAM set 13 (despertares seriados, N2). Datos ya explorados con otras medidas (J); no son ciegos a la etiqueta.
- y primaria: CE (experiencia con contenido) = 1 frente a NE = 0. CEWR excluido.
- Sensibilidad: CEWR como E (epochs_sens_CEWR.npz).
- ROIs: 4 regiones (frontal, central, parietal, occipital; 3 canales 10-20 cada una), 250 Hz, epocas de 10 s,
  >=5 epocas validas por despertar. Agrupacion de validacion cruzada: sujeto.
