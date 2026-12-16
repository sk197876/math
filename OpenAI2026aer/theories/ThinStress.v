(** OpenAI (2026), Lemma 8.1.
    The main term in the radial stress on the thin part. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates InnerProductUP InnerProductLaws Bilinear Hom HomInner
  MetricSubsetBackground InnerMetric HilbertFormCompactness HomNormBound InnerNorm InnerCauchy OrthonormalFamilies.
From Allard Require Import AllardHomInnerProduct AllardOrthogonalProjectors
  AllardGrassmann AllardProjectionGapDecomposition.
From Federer Require Import TensorUP HomSpaceTopology TraceDefinition TraceCyclic
  AdjointUP Adjoint HomInnerCoordinates HomInnerTrace EuclideanHomOperator.
From OpenAI2026aer Require Import RadialProjection TiltBlock TiltSpectrum.

From Federer Require Import RealNormUP InnerNormInequalities HomOperatorNorm.

From OpenAI2026aer Require Import LiftBlocks LiftMixed ShapeInverse WeightIdentity.

From OpenAI2026aer Require Import RadialShape ThinWeight.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ThinStress.
Variables (R : realType) (n m : nat).
Local Notation V := (R_n R n).
Local Notation G := (projection_grassmann R n m).
Local Notation B := (@euclidean_inner_product R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation hb := (inner_bilinear hB).
Local Notation basis := (@coordinate_basisP R n).
Local Notation N := (inner_norm hB).
Local Notation P T := (set_val (T : G) : Hom V V).
Local Notation H := (Hom V V).
Local Notation IP := (hom_inner hB hB basis).
Local Notation hIP := (hom_inner_productP hB hB basis).
Local Notation tr := (@trace_Hom R (real_two_nonzero R) V (Finite.clone 'I_n _)
  (@coordinate_basis R n) basis).
Local Notation Id := (hom_of_linear (linear_id V)).
Local Notation perp T := (Id - P T).
Local Notation adj L := (hom_of_linear (inner_adjoint hB hB basis (hom_as_linear L))).
Local Notation orth := (@coordinate_basis_orthonormal R n).
Local Notation ON := (@euclidean_operator_norm R n n).
Variables A L : H.
Hypotheses (small : 2 * ON A <= 1) (inv : cancel (Id-A) L)
  (inv' : cancel L (Id-A)).
Local Notation J := (Id-A).

Variable S : G.

Hypotheses (horizontal : forall x, P S (A x) = A x)
  (fixed : forall x, A (P S x) = A x)
  (sym : forall x y, B (A x) y = B x (A y)).

Variable T : G.
Local Notation b := (aer_radial_defect T).
Local Notation e := (aer_tilt S T).

(** Source for [aer_defect_difference]: blueprint in:collar,
    after eq:in:thinmass. Apply the parallelogram identity
    to the orthogonal projections on the complement of T. *)
Lemma aer_defect_difference (u v : V) :
  b u <= 2*b v+2*b (v-u).
Proof.
have est (x y : V) : B (x-y) (x-y) <= 2*B x x + 2*B y y.
  have le := inner_nonnegative hB (x+y).
  rewrite (bilDl hb) !(bilDr hb) in le.
  rewrite (bilBl hb) !(bilBr hb).
  by lra.
rewrite /aer_radial_defect /aer_tilt_form (linB (hom_linear (P T))).
have same : v-u-(P T v-P T u) = (v-P T v)-(u-P T u) by rewrite !opprD !opprK addrACA.
rewrite same.
have le := est (v-P T v) (v-P T v-(u-P T u)).
by rewrite opprB addrC subrK in le.
Qed.

(** Source for [aer_thin_stress]: blueprint in:collar,
    after eq:in:thinmass. The tilt controls the cost of
    replacing the unit radial vector by the inverse image
    under the shape operator. *)
Theorem aer_thin_stress (u : V) :
  P S u = u -> u = 0 \/ N u = 1 ->
  b u <= 2*b (L u)+2*(2*ON A)^+2*e.
Proof.
move=> tang radial.
have [first _ _] := aer_radial_horizontal inv inv' horizontal fixed sym tang.
have hd : P S (L u-u) = L u-u by rewrite (linB (hom_linear (P S))) first tang.
have gap : N (L u-u) <= 2*ON A.
  case: radial=> [->|unit]; last by have [_ g _] := aer_inverse_radius small inv' unit.
  rewrite (lin0 (hom_linear L)) subrr inner_norm0.
  exact: mulr_ge0 (ler0n _ _) (hom_operator_norm_nonnegative _ _ _ _).
apply: (le_trans (aer_defect_difference u (L u))).
rewrite lerD2l -mulrA (mulrC (_^+2) e).
apply: (ler_wpM2l (ler0n R 2)).
apply: (le_trans (aer_radial_defect_tilt T hd).1).
apply: (ler_wpM2l (andP (aer_tilt_trace_square S T).1).1).
have nonneg := inner_norm_nonnegative hB (L u-u).
exact: (lerXn2r 2 nonneg (le_trans nonneg gap) gap).
Qed.

End ThinStress.
