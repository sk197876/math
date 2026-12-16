(** OpenAI (2026), Lemma 2.2, blueprint lt:new-lift.
    Tangential part of the divergence of a lifted field. *)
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

From Federer Require Import RealNormUP InnerNormInequalities.

From OpenAI2026aer Require Import LiftBlocks LiftMixed ShapeInverse.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section LiftTangential.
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
Variables (A L G0 : H) (alpha : R).
Hypotheses (small : 2 * ON A <= 1) (major : ON A <= alpha)
  (inv : cancel (Id-A) L) (inv' : cancel L (Id-A)).
Local Notation W := (hom_comp (Id-A) (hom_comp G0 L)).

(** Source for [aer_inverse_on_unit]: blueprint lt:new-lift,
    eq:lt:lift:R. *)
Lemma aer_inverse_on_unit (a : V) :
  N a = 1 -> N (L a) <= 2 /\ N (L a-a) <= 2*alpha.
Proof.
move=> unit.
have [_ l0 l1] := aer_shape_inverse_norms small inv'.
have bound (Y : H) : N (Y a) <= ON Y.
  by have := hom_operator_norm_bound hB hB basis Y a; rewrite unit mulr1.
split; first exact: (le_trans (bound L) l0).
have diff : L a-a = (L-Id) a by rewrite (linB (hom_eval_linear _)) hom_of_linearE.
rewrite diff; apply: (le_trans (bound _) (le_trans l1 _)).
by rewrite ler_wpM2l ?ler0n.
Qed.

(** Source for [aer_lift_principal_trace]: blueprint lt:new-lift,
    eq:lt:lift:divergence. The factors cancel under the trace. *)
Lemma aer_lift_principal_trace : tr W = tr G0.
Proof.
rewrite (trace_cyclic _ _ (Id-A)).
congr (tr _); by apply: hom_ext=> x; rewrite !hom_compE inv.
Qed.

(** Source for [aer_lift_principal_error]: blueprint lt:new-lift,
    the estimate preceding eq:lt:lift:B-error. *)
Lemma aer_lift_principal_error a :
  N a = 1 -> `|B (W a) a - B (G0 a) a| <= 4 * alpha * ON G0.
Proof.
move=> unit.
have [big close] := aer_inverse_on_unit unit.
have bound (Y : H) v := hom_operator_norm_bound hB hB basis Y v.
have a0 : 0 <= ON A := hom_operator_norm_nonnegative _ _ _ _.
have g0 : 0 <= ON G0 := hom_operator_norm_nonnegative _ _ _ _.
have left := le_trans (bound G0 (L a-a)) (ler_wpM2l g0 close).
have right := le_trans (bound A (G0 (L a))) (ler_wpM2l a0
  (le_trans (bound G0 (L a)) (ler_wpM2l g0 big))).
have right' := le_trans right (ler_wpM2r (mulr_ge0 g0 (ler0n _ 2)) major).
have diff : W a - G0 a = G0 (L a-a) - A (G0 (L a)).
  rewrite !hom_compE (linB (hom_eval_linear _)) hom_of_linearE (linB (hom_linear G0)).
  exact: addrAC.
rewrite -(bilBl hb) diff.
have le := inner_cauchy hB (G0 (L a-a) - A (G0 (L a))) a.
rewrite unit mulr1 in le.
apply: (le_trans le); apply: (le_trans (inner_norm_triangle hB _ _)).
rewrite inner_normN; apply: (le_trans (lerD left right')).
by lra.
Qed.
Variables (Y : H) (Q : V -> V -> R) (beta d : R).
Hypotheses (horizontal : forall v, G0 (P S v) = G0 v)
  (commute : forall v, L (P S v) = P S (L v))
  (diag : forall a, P S a = a -> B (Y a) a = B (W a) a - Q (L a) a)
  (beta0 : 0 <= beta)
  (qbound : forall a v, P S a = a -> N a = 1 -> P S v = v -> `|Q v a| <= beta * N v)
  (diff : forall v a, Q (v-a) a = Q v a - Q a a)
  (traceQ : forall u : 'I_m -> V, orthonormal_family B u ->
    P S = frame_projector hB u -> d = \sum_i Q (u i) (u i)).

(** Source for [aer_lift_trace_error]: blueprint lt:new-lift,
    eq:lt:lift:K-error. Take the trace in a tangent frame before
    estimating the difference of the two arguments of Q. *)
Theorem aer_lift_trace_error :
  `|IP Y (P S) - tr G0 + d| <= m%:R * (beta * (2*alpha)).
Proof.
have [u [b [orthu frame fixu _ _]]] := aer_tilt_eigenframe S S.
have agree v : W (P S v) = W v.
  by rewrite !hom_compE commute horizontal.
rewrite -aer_lift_principal_trace (aer_horizontal_trace agree frame)
  (@traceQ _ orthu frame) frame frame_projector_hom_inner -sumrB -big_split /=.
have many : \sum_(i < m) (beta * (2*alpha)) = m%:R * (beta * (2*alpha)).
  by rewrite sumr_const card_ord [in RHS]mulr_natl.
rewrite -many; apply: (le_trans (ler_norm_sum _ _ _)); apply: ler_sum=> i _.
pose a := u i.
have fa : P S a = a := fixu i.
have unit : N a = 1 by apply: inner_norm_value; rewrite ?ler01 // /a orthu eqxx expr1n.
have tang : P S (L a-a) = L a-a by rewrite (linB (hom_linear (P S))) -commute fa.
have upper := le_trans (@qbound a _ fa unit tang)
  (ler_wpM2l beta0 (aer_inverse_on_unit unit).2).
change (is_true (`|B (Y a) a - B (W a) a + Q a a| <= beta * (2*alpha))).
rewrite (@diag _ fa) [B _ _ - Q _ _ - _]addrAC subrr add0r addrC -opprB normrN -diff.
exact upper.
Qed.
(** Source for [aer_lift_diagonal_error]: blueprint lt:new-lift,
    eq:lt:lift:B-error on a unit eigenvector of the tilt block. *)
Lemma aer_lift_diagonal_error a :
  P S a = a -> N a = 1 ->
  `|B (Y a) a - B (G0 a) a| <= 4 * alpha * ON G0 + 2 * beta.
Proof.
move=> fa unit.
have la : P S (L a) = L a by rewrite -commute fa.
have upper := le_trans (@qbound a _ fa unit la)
  (ler_wpM2l beta0 (aer_inverse_on_unit unit).1).
rewrite (@diag _ fa) addrAC [2 * beta]mulrC.
apply: (le_trans (ler_normD _ _)); rewrite normrN.
exact: lerD (aer_lift_principal_error unit) upper.
Qed.

(** Source for [aer_lift_tilt_error]: blueprint lt:new-lift,
    eq:lt:lift:B-error. Sum the diagonal estimates with the
    nonnegative eigenvalues of the tilt block as coefficients. *)
Theorem aer_lift_tilt_error :
  `|IP F Y - IP F G0| <= (4 * alpha * ON G0 + 2 * beta) * aer_tilt S T.
Proof.
have [u [b [orthu frame fixed eig bounds]]] := aer_tilt_eigenframe S T.
have fixedF v : F (P S v) = F v.
  by rewrite /aer_tilt_operator !hom_compE (orthogonal_projector_idempotent hs).
have sum : aer_tilt S T = \sum_i b i.
  rewrite aer_tilt_trace (aer_horizontal_trace fixedF frame).
  by apply: eq_bigr=> i _; rewrite eig (inner_scalel hB) orthu eqxx /= mulr1.
rewrite (inner_symmetric hIP F Y) (inner_symmetric hIP F G0)
  !(aer_horizontal_pairing _ fixedF frame) -sumrB sum mulr_sumr.
apply: (le_trans (ler_norm_sum _ _ _)); apply: ler_sum=> i _.
have unit : N (u i) = 1 by apply: inner_norm_value; rewrite ?ler01 // orthu eqxx expr1n.
have b0 := (andP (bounds i)).1.
rewrite eig !(inner_scaler hB) -mulrBr normrM (ger0_norm b0) [leRHS]mulrC.
apply: (ler_wpM2l b0); exact: aer_lift_diagonal_error (fixed i) unit.
Qed.
End LiftTangential.
