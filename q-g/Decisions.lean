/-!
# Decisions.lean: fragmento gaussiano Q_G (decisiones D1-D8)

Estado: redactado por un asistente de IA (Perplexity) a petición del autor, no revisado
por el autor y NO COMPILADO todavía. No forma parte de `SHA256SUMS` ni del archivo
verificado de la versión 1.3; sus etiquetas [L] y [M] no le aplican.

Lean 4 (core, sin Mathlib). Los valores de las matrices viven en un tipo arbitrario
`α` (para Q_G, los reales); las condiciones de estacionariedad y de covarianza definida
positiva de D1 y D5 no se expresan aquí porque requieren Mathlib.

Contenido: (1) permutaciones de unidades; (2) sistemas con acoplamiento A y covarianza S;
(3) el isomorfismo por permutación de D4 y su carácter de equivalencia; (4) admisibilidad
de un descriptor invariante por permutaciones; (5) no vacuidad abstracta.

No se afirma nada sobre J, ni sobre S_u, ni sobre Q.
-/

namespace QG

structure Perm (n : Nat) where
  f : Fin n → Fin n
  g : Fin n → Fin n
  gf : ∀ i, g (f i) = i
  fg : ∀ i, f (g i) = i

def Perm.refl (n : Nat) : Perm n :=
  ⟨fun i => i, fun i => i, fun _ => rfl, fun _ => rfl⟩

def Perm.symm {n : Nat} (p : Perm n) : Perm n :=
  ⟨p.g, p.f, p.fg, p.gf⟩

def Perm.trans {n : Nat} (p q : Perm n) : Perm n :=
  ⟨fun i => q.f (p.f i), fun i => p.g (q.g i),
    fun i => by
      show p.g (q.g (q.f (p.f i))) = i
      rw [q.gf, p.gf],
    fun i => by
      show q.f (p.f (p.g (q.g i))) = i
      rw [p.fg, q.fg]⟩

/-- Un sistema de n unidades: acoplamiento `A` y covarianza de ruido `S`. -/
structure Sys (α : Type) (n : Nat) where
  A : Fin n → Fin n → α
  S : Fin n → Fin n → α

/-- Reetiquetado de las unidades por una permutación. -/
def Sys.permute {α : Type} {n : Nat} (p : Perm n) (x : Sys α n) : Sys α n :=
  ⟨fun i j => x.A (p.f i) (p.f j), fun i j => x.S (p.f i) (p.f j)⟩

/-- D4: isomorfismo por permutación de unidades. -/
def Iso {α : Type} {n : Nat} (x y : Sys α n) : Prop :=
  ∃ p : Perm n, y = x.permute p

theorem iso_refl {α : Type} {n : Nat} (x : Sys α n) : Iso x x :=
  ⟨Perm.refl n, rfl⟩

theorem iso_symm {α : Type} {n : Nat} {x y : Sys α n} : Iso x y → Iso y x := by
  intro hxy
  cases hxy with
  | intro p hp =>
    subst hp
    refine ⟨p.symm, ?_⟩
    cases x with
    | mk xA xS =>
      show Sys.mk xA xS = Sys.mk (fun i j => xA (p.f (p.g i)) (p.f (p.g j)))
        (fun i j => xS (p.f (p.g i)) (p.f (p.g j)))
      have hA : (fun i j => xA (p.f (p.g i)) (p.f (p.g j))) = xA :=
        funext fun i => funext fun j => by
          show xA (p.f (p.g i)) (p.f (p.g j)) = xA i j
          rw [p.fg, p.fg]
      have hS : (fun i j => xS (p.f (p.g i)) (p.f (p.g j))) = xS :=
        funext fun i => funext fun j => by
          show xS (p.f (p.g i)) (p.f (p.g j)) = xS i j
          rw [p.fg, p.fg]
      rw [hA, hS]

theorem iso_trans {α : Type} {n : Nat} {x y z : Sys α n} :
    Iso x y → Iso y z → Iso x z := by
  intro hxy hyz
  cases hxy with
  | intro p hp =>
    cases hyz with
    | intro q hq =>
      subst hp
      subst hq
      exact ⟨q.trans p, rfl⟩

/-- D4: el isomorfismo por permutación es una relación de equivalencia. -/
theorem iso_equivalence (α : Type) (n : Nat) : Equivalence (@Iso α n) :=
  ⟨iso_refl, iso_symm, iso_trans⟩

/-- `x` respeta la relación `R`. -/
def Respects {D X : Type} (R : D → D → Prop) (x : D → X) : Prop :=
  ∀ s t : D, R s t → x s = x t

/-- Un descriptor invariante por reetiquetado de unidades. -/
def PermInvariant {α V : Type} {n : Nat} (Φ : Sys α n → V) : Prop :=
  ∀ (p : Perm n) (x : Sys α n), Φ (x.permute p) = Φ x

/-- Admisibilidad (D4 y D5): un descriptor invariante por permutaciones respeta el
isomorfismo. Para J queda por probar que es invariante por permutaciones. -/
theorem admissible_of_perm_invariant {α V : Type} {n : Nat} {Φ : Sys α n → V}
    (h : PermInvariant Φ) : Respects Iso Φ := by
  intro x y hxy
  cases hxy with
  | intro p hp =>
    rw [hp]
    exact (h p x).symm

/-- D6, parte abstracta: con un valor en `α` hay un sistema. El testigo con números
reales y las condiciones de D1 y D5 requiere Mathlib y queda pendiente. -/
theorem sys_nonempty {α : Type} (a : α) (n : Nat) : Nonempty (Sys α n) :=
  ⟨⟨fun _ _ => a, fun _ _ => a⟩⟩

end QG
