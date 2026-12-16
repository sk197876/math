(** OpenAI (2026), Lemma 7.2. Stress on a projected direction. *)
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
From OpenAI2026aer Require Import RadialShape.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureRadialShape.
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


(** Source for [aer_failure_radial_gap]: blueprint eq:ce:limitidentities.
    The projected direction may be shorter than a unit vector. *)
Lemma aer_failure_radial_gap (u : V) :
  N u <= 1 -> N (J u-L u) <= 3*ON A.
Proof.
move=> unit.
have [_ _ bd] := aer_shape_inverse_norms small inv'.
have upper (D : H) : N (D u) <= ON D.
  apply: (le_trans (hom_operator_norm_bound hB hB basis _ _)).
  rewrite -[leRHS]mulr1.
  exact (ler_wpM2l (hom_operator_norm_nonnegative _ _ _ _) unit).
have d := le_trans (upper (L-Id)) bd.
rewrite (linB (hom_eval_linear _)) hom_of_linearE in d.
rewrite (linB (hom_eval_linear _)) hom_of_linearE.
have eqn : u-A u-L u = -(L u-u) + -(A u) by rewrite opprB addrAC.
change (N (u-A u-L u) <= 3*ON A).
rewrite eqn; apply: (le_trans (inner_norm_triangle hB _ _)).
rewrite !inner_normN.
have := upper A; lra.
Qed.

Variable S : G.
Hypotheses (horizontal : forall x, P S (A x) = A x)
  (fixed : forall x, A (P S x) = A x)
  (sym : forall x y, B (A x) y = B x (A y)).

(** Source for [aer_failure_radial_difference]: blueprint
    eq:ce:limitidentities. The difference vector remains
    tangent to the graph, so its tilt costs the ordinary
    tilt of the plane. *)
Theorem aer_failure_radial_difference (T : G) (u : V) :
  P S u = u -> N u <= 1 ->
  (aer_tilt_form T (L u) (J u)-aer_radial_defect T (L u))^+2 <=
    aer_radial_defect T (L u) * (aer_tilt S T * (3*ON A)^+2).
Proof.
move=> tang radial.
have [first second _] := @aer_radial_horizontal R n m A L inv inv' S
  horizontal fixed sym u tang.
have hd : P S (J u-L u) = J u-L u by rewrite (linB (hom_linear (P S))) second first.
have gap := aer_failure_radial_gap radial.
have diff : aer_tilt_form T (L u) (J u)-aer_radial_defect T (L u) =
    aer_tilt_form T (L u) (J u-L u).
  by rewrite /aer_radial_defect !aer_tilt_formE !(bilBr hb); ring.
rewrite diff.
apply: (le_trans (aer_tilt_form_cauchy _ _ _)).
apply: (ler_wpM2l (andP (aer_radial_defect_bounds T (L u))).1).
apply: (le_trans (aer_radial_defect_tilt T hd).1).
apply: (ler_wpM2l (andP (aer_tilt_trace_square S T).1).1).
have nonneg := inner_norm_nonnegative hB (J u-L u).
exact: (lerXn2r 2 nonneg (le_trans nonneg gap) gap).
Qed.
End FailureRadialShape.
