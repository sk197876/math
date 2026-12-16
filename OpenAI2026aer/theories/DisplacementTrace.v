(** OpenAI (2026), Lemma 7.1 and Lemma 8.2, blueprint
    eq:ce:normaltrace and eq:in:normalflux. The normal displacement
    has a divergence with leading term the tilt. *)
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

From OpenAI2026aer Require Import LiftBlocks LiftMixed ShapeInverse.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DisplacementTrace.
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
Variables S T : G.
Local Notation F := (aer_tilt_operator S T).
Local Notation M := (aer_mixed_operator S T).
Local Notation hs := (projection_grassmannP S).
Local Notation ht := (projection_grassmannP T).
Local Notation ON := (@euclidean_operator_norm R n n).
(** Source for [aer_horizontal_pairing]: blueprint ce:fit,
    eq:ce:normaltrace. Only the horizontal block of T enters
    the pairing with a horizontal endomorphism. *)
Lemma aer_horizontal_pairing (Y : H) :
  (forall x, P S (Y x) = Y x) -> (forall x, Y (P S x) = Y x) ->
  IP Y (P T) = tr Y - tr (hom_comp Y F).
Proof.
move=> image fixed.
have insert : hom_comp Y (P T) = hom_comp (P S) (hom_comp Y (P T)).
  by apply: hom_ext=> x; rewrite !hom_compE image.
have block : hom_comp (hom_comp Y (P T)) (P S) = Y - hom_comp Y F.
  have eqn : hom_comp (hom_comp Y (P T)) (P S) =
      hom_comp Y (hom_comp (P S) (hom_comp (P T) (P S))).
    by apply: hom_ext=> x; rewrite !hom_compE fixed.
  rewrite eqn aer_horizontal_block.
  by apply: hom_ext=> x; rewrite !hom_compE !(linB (hom_eval_linear _))
    (linB (hom_linear Y)) fixed.
by rewrite (allard_2_3_5 ht Y).2 insert (trace_cyclic _ _ (P S)) block linearB.
Qed.

Variables A L : H.
Hypotheses (horizontal : forall x, P S (A x) = A x)
  (fixed : forall x, A (P S x) = A x)
  (sym : forall x y, B (A x) y = B x (A y))
  (small : 2 * ON A <= 1) (inv : cancel (Id-A) L) (inv' : cancel L (Id-A)).
Local Notation Y := (L-Id).
Local Notation D := (hom_comp L (P S)).

(** Source for [aer_inverse_difference]: blueprint ce:fit,
    eq:ce:normaltrace. The inverse differs from the identity by
    a horizontal endomorphism, also on the whole ambient space. *)
Lemma aer_inverse_difference :
  [ /\ forall x, Y x = A (L x), forall x, P S (Y x) = Y x,
    forall x, Y (P S x) = Y x & D = P S + Y ].
Proof.
have eqn x : Y x = A (L x).
  rewrite (linB (hom_eval_linear x)) hom_of_linearE.
  change (L x - x = A (L x)).
  by rewrite -[in X in _ - X = _](inv' x) (linB (hom_eval_linear _)) hom_of_linearE subKr.
have [_ commute _] := aer_shape_inverse_structure horizontal fixed sym inv inv'.
have hor x : Y (P S x) = Y x by rewrite !eqn commute fixed.
split=> //.
- by move=> x; rewrite eqn horizontal.
apply: hom_ext=> x; rewrite hom_compE hom_addE -hor (linB (hom_eval_linear _)) hom_of_linearE.
by rewrite addrC subrK.
Qed.
(** Source for [aer_inverse_trace_remainder]: blueprint ce:fit,
    eq:ce:normaltrace. The remainder on each unit tangent vector
    is at most twice the squared operator norm of A. *)
Lemma aer_inverse_trace_remainder :
  `|tr Y - tr A| <= m%:R * (2 * ON A ^+ 2).
Proof.
have [eqn _ hy _] := aer_inverse_difference.
have [_ _ close] := aer_shape_inverse_norms small inv'.
have [u [orthu frame]] := projection_grassmann_frame S.
have sum : m%:R * (2 * ON A ^+ 2) = \sum_(a < m) (2 * ON A ^+ 2).
  by rewrite sumr_const card_ord mulr_natl.
rewrite (aer_horizontal_trace hy frame) (aer_horizontal_trace fixed frame) -sumrB sum.
apply: (le_trans (ler_norm_sum _ _ _)); apply: ler_sum=> a _.
have unit : N (u a) = 1.
  by apply: inner_norm_value; [exact: ler01|rewrite orthu eqxx /= expr1n].
have err : Y (u a) - A (u a) = A (Y (u a)).
  by rewrite [in LHS]eqn (linB (hom_eval_linear _)) hom_of_linearE (linB (hom_linear A)).
rewrite -(bilBl hb) err.
have bound := inner_cauchy hB (A (Y (u a))) (u a).
rewrite unit mulr1 in bound.
have iy := hom_operator_norm_bound hB hB basis Y (u a); rewrite unit mulr1 in iy.
apply: (le_trans bound (le_trans (hom_operator_norm_bound hB hB basis A _) _)).
rewrite expr2 mulrCA.
exact: (ler_wpM2l (hom_operator_norm_nonnegative _ _ _ _) (le_trans iy close)).
Qed.

(** Source for [aer_displacement_trace]: blueprint ce:fit,
    eq:ce:normaltrace. This is the exact normal-displacement
    divergence and its error bound. *)
Theorem aer_displacement_trace :
  IP (Id-D) (P T) = aer_tilt S T - tr Y + tr (hom_comp Y F) /\
  `|IP (Id-D) (P T) - (aer_tilt S T - tr A)| <=
    m%:R * (2 * ON A ^+ 2) + 2 * ON A * aer_tilt S T.
Proof.
have [_ image hy eqn] := aer_inverse_difference.
have id : IP (Id-D) (P T) = aer_tilt S T - tr Y + tr (hom_comp Y F).
  rewrite eqn opprD addrA (bilBl (inner_bilinear hIP)) -aer_tilt_swap
    (aer_horizontal_pairing image hy).
  by ring.
split=> //; rewrite id.
have err := aer_inverse_trace_remainder.
have e0 := (andP (aer_tilt_trace_square S T).1).1.
have [_ _ close] := aer_shape_inverse_norms small inv'.
have bd := le_trans (aer_tilt_trace_test S T Y)
  (ler_wpM2r e0 close).
have diff : aer_tilt S T - tr Y + tr (hom_comp Y F) - (aer_tilt S T - tr A) =
    -(tr Y - tr A) + tr (hom_comp Y F) by ring.
rewrite diff; apply: (le_trans (ler_normD _ _)).
by rewrite normrN; exact: lerD err bd.
Qed.
End DisplacementTrace.
