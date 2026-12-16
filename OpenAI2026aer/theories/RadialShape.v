(** OpenAI (2026), Lemma 8.2, blueprint in:new-variables and
    in:frequency. The radial vector under the inverse shape operator. *)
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

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RadialShape.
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

(** Source for [aer_inverse_radius]: blueprint in:new-variables,
    eq:in:weightcomparison. The radial vector has length at
    least two thirds away from the central fibre. *)
Lemma aer_inverse_radius (u : V) :
  N u = 1 ->
  [ /\ 2/3 <= N (L u) <= 2, N (L u-u) <= 2*ON A &
    N (J u-L u) <= 3*ON A ].
Proof.
move=> unit.
have [bj bl bd] := aer_shape_inverse_norms small inv'.
have bound (D : H) (x : V) : N (D x) <= ON D * N x by exact: hom_operator_norm_bound.
have lower := le_trans (bound J (L u)) (ler_wpM2r (inner_norm_nonnegative hB (L u)) bj).
rewrite inv' unit in lower.
have upper (D : H) : N (D u) <= ON D by have := bound D u; rewrite unit mulr1.
have d := le_trans (upper (L-Id)) bd.
rewrite (linB (hom_eval_linear _)) hom_of_linearE in d.
split=> //.
- apply/andP; split; first by lra.
  exact: le_trans (upper L) bl.
rewrite (linB (hom_eval_linear _)) hom_of_linearE.
have eqn : u-A u-L u = -(L u-u) + -(A u) by rewrite opprB addrAC.
change (N (u-A u-L u) <= 3*ON A).
rewrite eqn; apply: (le_trans (inner_norm_triangle hB _ _)).
rewrite !inner_normN.
have := upper A; lra.
Qed.
(** Source for [aer_inverse_radius_factor]: blueprint in:frequency,
    eq:in:heightidentity. Bound the error made by replacing the
    denominator by one. *)
Lemma aer_inverse_radius_factor (u : V) :
  N u = 1 ->
  1 <= 4*(N (L u))^+2 /\ `|((N (L u))^+2)^-1 - 1| <= 24*ON A.
Proof.
move=> unit.
have [/andP[lo hi] diff _] := aer_inverse_radius unit.
have up := inner_norm_triangle hB (L u-u) u.
rewrite subrK unit in up.
have low := inner_norm_triangle hB (-(L u-u)) (L u).
rewrite inner_normN opprB subrK unit in low.
pose w := N (L u).
have a0 : 0 <= ON A := hom_operator_norm_nonnegative _ _ _ _.
have mag : 1 <= 4*w^+2 by rewrite expr2 /w; nra.
split=> //.
have w0 : 0 < w^+2 by lra.
have err : `|1-w| <= 2*ON A by rewrite ler_norml /w; apply/andP; split; lra.
have sum : `|1+w| <= 3 by rewrite ger0_norm /w; lra.
have ww := ler_pM (normr_ge0 _) (normr_ge0 _) err sum.
rewrite -normrM -subr_sqr expr1n in ww.
change (`|(w^+2)^-1-1| <= 24*ON A).
have eqn : (w^+2)^-1-1 = (1-w^+2)/w^+2 by rewrite mulrBl mul1r divff ?gt_eqF.
rewrite eqn normrM normfV (ger0_norm (ltW w0)) ler_pdivrMr //.
have := ler_wpM2l a0 mag; nra.
Qed.

Variable S : G.
Hypotheses (horizontal : forall x, P S (A x) = A x)
  (fixed : forall x, A (P S x) = A x)
  (sym : forall x y, B (A x) y = B x (A y)).

(** Source for [aer_radial_horizontal]: blueprint in:frequency,
    eq:in:horizontalidentity. The lifted radial vectors pair to
    one off the central fibre. *)
Lemma aer_radial_horizontal (u : V) :
  P S u = u ->
  [ /\ P S (L u) = L u, P S (J u) = J u & B (L u) (J u) = (N u)^+2 ].
Proof.
move=> tang.
have [ls comm _] := aer_shape_inverse_structure horizontal fixed sym inv inv'.
split.
- by rewrite -comm tang.
- by rewrite (linB (hom_eval_linear _)) hom_of_linearE (linB (hom_linear (P S))) horizontal tang.
by rewrite ls inv inner_norm_sqr.
Qed.
Variable T : G.

(** Source for [aer_lifted_factor]: blueprint in:new-variables,
    eq:in:weightcomparison. Both estimates hold for the same
    radial factor. *)
Theorem aer_lifted_factor (u : V) :
  P S u = u -> u = 0 \/ N u = 1 ->
  1-aer_radial_factor T (L u) <= aer_tilt S T /\
  1-aer_radial_factor T (L u) <= 4*aer_radial_defect T (L u).
Proof.
move=> tang radial.
have [first _ _] := aer_radial_horizontal tang.
split; first exact: (aer_radial_defect_tilt T first).2.
apply: aer_factor_defect.
case: radial=> [->|unit]; first by left; rewrite (lin0 (hom_linear L)).
right; exact: (aer_inverse_radius_factor unit).1.
Qed.

(** Source for [aer_stress_difference]: blueprint in:frequency,
    eq:in:radialreplacement. Square the error before applying
    the integral Cauchy inequality. *)
Theorem aer_stress_difference (u : V) :
  P S u = u -> u = 0 \/ N u = 1 ->
  (aer_tilt_form T (L u) (J u)-aer_radial_defect T (L u))^+2 <=
    aer_radial_defect T (L u) * (aer_tilt S T * (3*ON A)^+2).
Proof.
move=> tang radial.
have [first second _] := aer_radial_horizontal tang.
have hd : P S (J u-L u) = J u-L u by rewrite (linB (hom_linear (P S))) second first.
have gap : N (J u-L u) <= 3*ON A.
  case: radial=> [->|unit]; last by have [_ _ g] := aer_inverse_radius unit.
  rewrite (lin0 (hom_linear L)) (lin0 (hom_linear J)) subrr inner_norm0.
  exact: mulr_ge0 (ler0n _ _) (hom_operator_norm_nonnegative _ _ _ _).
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
End RadialShape.
