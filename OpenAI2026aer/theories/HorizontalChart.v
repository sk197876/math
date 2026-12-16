(** OpenAI (2026), Lemmas 2.9 and 2.10. Comparison of the
    chart differential with the orthonormal horizontal frame. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals ereal topology ring lra.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormDifferentialUP
  NormDifferentialDirectional NormClassOneUP NormRegularity NormRegularityOperations
  InnerMetric InnerNorm InnerCauchy InnerNormInequalities GrassmannAbbreviations
  EuclideanInnerProduct HilbertFormCompactness InnerProductUP InnerProductLaws
  TraceDefinition TraceCyclic HomInner HomInnerCoordinates HomInnerTrace OrthonormalFamilies
  FiniteCoordinates EuclideanHomOperator HomOperatorNorm HomNormBound HomSpaceTopology.
From Allard Require Import AllardHomInnerProduct AllardOrthogonalProjectors
  AllardGrassmann AllardProjectionGapDecomposition.
From OpenAI2026aer Require Import RadialProjection TiltBlock TiltSpectrum LiftBlocks
  GaussianKernel GaussianDifferentiation GaussianField GaussianTrace ChartTrace HorizontalFrame.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HorizontalChart.
Variables (R : realType) (m n : nat).
Local Notation T := (R_n R m).
Local Notation V := (R_n R n).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation NT := (inner_norm hA).
Local Notation N := (inner_norm hB).
Local Notation GT := (inner_norm_real_norm hA).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation Y := (inner_metric_space hA).
Local Notation X := (inner_metric_space hB).
Local Notation H := (Hom V V).
Local Notation J := (Hom T V).
Local Notation basis := (@coordinate_basisP R n).
Local Notation G := (projection_grassmann R n m).
Local Notation P Q := (set_val (Q : G) : H).
Local Notation IP := (hom_inner hB hB basis).
Local Notation tr := (@trace_Hom R (real_two_nonzero R) T (Finite.clone 'I_m _)
  (@coordinate_basis R m) (@coordinate_basisP R m)).
Local Notation Tr := (@trace_Hom R (real_two_nonzero R) V (Finite.clone 'I_n _)
  (@coordinate_basis R n) basis).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation OT := (@euclidean_operator_norm R m m).
Variables (Q : G) (E : J) (F : Hom V T).
Hypothesis frame : aer_horizontal_frame Q E F.
Variables (l d : R) (M : J).
Local Notation lift := (aer_horizontal_transport E F).

(** Source for [aer_horizontal_chart]: blueprint st:scaling,
    eq:st:centre and lt:gaussian. Here M is the derivative of
    the scaled parametrisation and d bounds the deviation of
    the normalised derivative from E. *)
Record aer_horizontal_chart : Prop := {
  aer_horizontal_scale : 0 < l;
  aer_horizontal_deviation : 0 <= d;
  aer_horizontal_lower : forall v, l*NT v <= 2*N (M v);
  aer_horizontal_upper : forall v, N (M v) <= 2 * l*NT v;
  aer_horizontal_difference : forall v, N (M v-l *: E v) <= d * l*NT v;
  aer_horizontal_range : forall w, exists v, M v = P Q w
}.

Hypothesis metric : aer_horizontal_chart.
Local Notation lp := (aer_horizontal_scale metric).
Local Notation dn := (aer_horizontal_deviation metric).

(** Source for [aer_horizontal_chart_inverse]: blueprint lt:gaussian,
    eq:lt:gaussian-curved. Compare vectors representing the same
    tangent vector in the two coordinate systems. *)
Lemma aer_horizontal_chart_inverse (v : T) (w : V) :
  M v = P Q w -> NT (l *: v - F w) <= d * l*NT v.
Proof.
move=> eqn.
rewrite -(@aer_horizontal_length _ _ _ _ _ _ frame) (linB (hom_linear E))
  (linZ (hom_linear E)) (aer_horizontal_projection frame) -eqn -opprB inner_normN.
exact (aer_horizontal_difference metric v).
Qed.

(** Source for [aer_horizontal_principal]: blueprint lt:gaussian,
    proof of eq:lt:gaussian-curved. Compare the principal parts
    on a vector w before bounding the inverse of M. *)
Lemma aer_horizontal_principal (v : T) (w : V) (D : Hom T T) :
  M v = P Q w ->
  N (M (D v) - lift D w) <= 2*d*OT D*(l*NT v).
Proof.
move=> eqn.
have norm0 := hom_operator_norm_nonnegative hA hA (@coordinate_basisP R m) D.
have bound := hom_operator_norm_bound hA hA (@coordinate_basisP R m) D.
have first := le_trans (aer_horizontal_difference metric (D v))
  (ler_wpM2l (mulr_ge0 dn (ltW lp)) (bound v)).
have second := le_trans (bound (l *: v - F w))
  (ler_wpM2l norm0 (aer_horizontal_chart_inverse eqn)).
have step : N (l *: E (D v) - lift D w) <= OT D * (d * l*NT v).
  rewrite /aer_horizontal_transport !hom_compE -(linZ (hom_linear E))
    -(linB (hom_linear E)) (aer_horizontal_length frame)
    -(linZ (hom_linear D)) -(linB (hom_linear D)).
  exact second.
rewrite -[M (D v)](subrK (l *: E (D v))) -addrA.
apply: (le_trans (inner_norm_triangle hB _ _)).
apply: (le_trans (lerD first step)).
change (is_true (d * l*(OT D*NT v) + OT D*(d * l*NT v) <= 2*d*OT D*(l*NT v))).
by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.
(** Source for [aer_horizontal_comparison]: blueprint lt:gaussian.
    The number b accounts for the second derivative of the chart
    and the derivative of the cut-off. Project on both sides
    and use the lower length bound on M. *)
Theorem aer_horizontal_comparison (Z : H) (D : Hom T T) (b : R) :
  0 <= b ->
  (forall v, N (Z (M v) - M (D v)) <= b*(l*NT v)) ->
  ON (aer_tangent_block Q Z - lift D) <= 2*(b+2*d*OT D).
Proof.
move=> bn err.
have pos : 0 <= b+2*d*OT D := addr_ge0 bn
  (mulr_ge0 (mulr_ge0 (ler0n R 2) dn)
    (hom_operator_norm_nonnegative hA hA (@coordinate_basisP R m) D)).
apply: (@hom_operator_norm_least R V V B B hB hB n _ basis _ _
  (mulr_ge0 (ler0n R 2) pos))=> w.
have [v eqn] := aer_horizontal_range metric w.
have pr := projection_grassmannP Q.
have proj z := (allard_projector_nonexpansion (orthogonal_projector_idempotent pr)
  (orthogonal_projector_symmetric pr) z).1.
have vw : l*NT v <= 2*N w.
  apply: (le_trans (aer_horizontal_lower metric v)).
  by rewrite eqn; exact: (ler_wpM2l (ler0n R 2) (proj w)).
have fixed : P Q (lift D w) = lift D w := aer_horizontal_fixed frame _.
rewrite (linB (hom_eval_linear w)) /aer_tangent_block
  (hom_compE (P Q)) (hom_compE Z) -eqn -{1}fixed -(linB (hom_linear (P Q))).
apply: (le_trans (proj _)).
rewrite -[Z (M v)](subrK (M (D v))) -addrA.
apply: (le_trans (inner_norm_triangle hB _ _)).
apply: (le_trans (lerD (err v) (aer_horizontal_principal D eqn))).
by rewrite -mulrDl [2 * (b + _)]mulrC -[leRHS]mulrA; exact (ler_wpM2l pos vw).
Qed.
(** Source for [aer_horizontal_product]: blueprint lt:gaussian.
    Here a denotes the field in coordinates, L its derivative
    and D the part obtained by keeping the cut-off fixed. *)
Theorem aer_horizontal_product (Z : H) (L D : Hom T T) (a : T)
    (DM : Hom T J) (b c : R) :
  (forall v w, N (DM v w) <= d * l * NT v * NT w) ->
  (forall v, Z (M v) = DM v a + M (L v)) ->
  NT a <= b -> OT D <= b -> 0 <= c ->
  (forall v, NT (L v - D v) <= c * NT v) ->
  ON (aer_tangent_block Q Z - lift D) <= 6*d*b + 4*c.
Proof.
move=> second rule ab db cn diff.
have bn := le_trans (inner_norm_nonnegative hA _) ab.
have two := ler0n R 2.
have nonneg := addr_ge0 (mulr_ge0 dn bn) (mulr_ge0 two cn).
have err v : N (Z (M v) - M (D v)) <= (d*b + 2*c)*(l*NT v).
  rewrite rule -addrA -(linB (hom_linear M)).
  have vn := inner_norm_nonnegative hA v.
  have first := le_trans (second v a)
    (ler_wpM2l (mulr_ge0 (mulr_ge0 dn (ltW lp)) vn) ab).
  have next := le_trans (aer_horizontal_upper metric (L v-D v))
    (ler_wpM2l (mulr_ge0 two (ltW lp)) (diff v)).
  apply: (le_trans (inner_norm_triangle hB _ _)).
  apply: (le_trans (lerD first next)).
  by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
apply: (le_trans (aer_horizontal_comparison nonneg err)).
apply: (le_trans (ler_wpM2l two (lerD (lexx _) (ler_wpM2l (mulr_ge0 two dn) db)))).
by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.
End HorizontalChart.
