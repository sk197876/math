(** OpenAI (2026), Lemma 2.2, blueprint lt:new-lift.
    Cancellation between the two mixed blocks of the lift. *)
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

From OpenAI2026aer Require Import LiftBlocks LiftMixed LiftTangential ShapeInverse.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section LiftEstimate.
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
Variables (A L Y : H) (k r : R) (X : V).
Local Notation alpha := (k*r).
Local Notation beta := (k^+2*r*N X).
Local Notation e := (aer_tilt S T).
Hypotheses (k0 : 0 <= k) (r0 : 0 <= r)
  (small : 2 * ON A <= 1) (major : ON A <= alpha)
  (inv : cancel (Id-A) L) (inv' : cancel L (Id-A))
  (commute : forall v, L (P S v) = P S (L v)).

(** Source for [aer_mixed_cancellation]: blueprint lt:new-lift,
    the two identities preceding eq:lt:lift:mixed. Keep the two
    terms with arguments L a−a and A X. *)
Lemma aer_mixed_cancellation (Xi : Hom V H) :
  P S X = X -> P S (A X) = A X ->
  (forall v w, P S v = v -> P S w = w -> N (Xi v w) <= k * N v * N w) ->
  (forall a v, P S a = a -> P S v = 0 ->
    B (Y a) v = B (Xi (L a) (X-A X)) v) ->
  (forall a v, P S a = a -> P S v = 0 ->
    B a (Y v) = - B (Xi a X) v) ->
  forall a v, P S a = a -> N a = 1 -> P S v = 0 ->
    `|B (Y a) v + B a (Y v)| <= 4 * beta * N v.
Proof.
move=> fixed ax bound tang normal a v fa unit nv.
have [big close] := @aer_inverse_on_unit R n A L alpha small major inv' a unit.
have la : P S (L a) = L a by rewrite -commute fa.
have da : P S (L a-a) = L a-a by rewrite (linB (hom_linear _)) la fa.
have h := @bound _ _ da fixed.
have g := @bound _ _ la ax.
have x0 := inner_norm_nonnegative hB X.
have axb := le_trans (hom_operator_norm_bound hB hB basis A X) (ler_wpM2r x0 major).
have one := le_trans h (ler_wpM2r x0 (ler_wpM2l k0 close)).
have two := le_trans g (ler_pM (mulr_ge0 k0 (inner_norm_nonnegative hB _))
  (inner_norm_nonnegative hB _) (ler_wpM2l k0 big) axb).
have eqn : Xi (L a) (X-A X) - Xi a X = Xi (L a-a) X - Xi (L a) (A X).
  by rewrite ![Xi (_ - _)](linB (hom_linear Xi)) (linB (hom_eval_linear _))
    (linB (hom_linear (Xi (L a)))) addrAC.
rewrite (@tang a v fa nv) (@normal a v fa nv) -(bilBl hb) eqn.
apply: (le_trans (inner_cauchy hB _ _)); apply: (ler_wpM2r (inner_norm_nonnegative hB v)).
apply: (le_trans (inner_norm_triangle hB _ _)); rewrite inner_normN.
apply: (le_trans (lerD one two)); rewrite le_eqVlt.
by apply/orP; left; apply/eqP; ring.
Qed.
(** Source for [aer_lift_sum]: blueprint lt:new-lift, last
    display of the proof. Use e ≤ √m √e for the term containing
    the differential of the extended second fundamental form. *)
Lemma aer_lift_sum (g : R) :
  m%:R * (beta * (2 * alpha)) + (4 * alpha * g + 2 * beta) * e +
    Num.sqrt (m%:R : R) * (4 * beta) * Num.sqrt e <=
  4*k*r*e*g + (2 * m%:R*k^+3*r^+2 + 6*Num.sqrt (m%:R : R)*k^+2*Num.sqrt e*r)*N X.
Proof.
have /andP [e0 em] := (aer_tilt_trace_square S T).1.
have root := ler_wpM2r (sqrtr_ge0 e) (ler_wsqrtr em).
rewrite -expr2 sqr_sqrtr // in root.
have b0 : 0 <= beta by rewrite !mulr_ge0 ?sqr_ge0 ?inner_norm_nonnegative.
rewrite [(4 * alpha * g + 2 * beta) * e]mulrDl.
have h := ler_wpM2l (mulr_ge0 (ler0n _ 2) b0) root.
apply: (le_trans (lerD (lerD (lexx _) (lerD (lexx _) h)) (lexx _))).
by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.
Variables (G0 : H) (Q : V -> V -> R) (d : R).
Local Notation W := (hom_comp (Id-A) (hom_comp G0 L)).

(** Source for [aer_lift_estimate]: blueprint lt:new-lift,
    eq:lt:lift:main. The scalar d is the contraction of the
    derivative of mean curvature with the displacement. *)
Theorem aer_lift_estimate :
  (forall v, G0 (P S v) = G0 v) ->
  (forall v, P S v = 0 -> P S (Y v) = Y v) ->
  (forall a v, P S a = a -> N a = 1 -> P S v = 0 ->
    `|B (Y a) v + B a (Y v)| <= 4 * beta * N v) ->
  (forall a, P S a = a -> B (Y a) a = B (W a) a - Q (L a) a) ->
  (forall a v, P S a = a -> N a = 1 -> P S v = v -> `|Q v a| <= beta * N v) ->
  (forall v a, Q (v-a) a = Q v a - Q a a) ->
  (forall u : 'I_m -> V, orthonormal_family B u ->
    P S = frame_projector hB u -> d = \sum_i Q (u i) (u i)) ->
  `|IP Y (P T) - tr G0 + IP F G0 + d| <=
    4*k*r*e*ON G0 +
    (2 * m%:R*k^+3*r^+2 + 6*Num.sqrt (m%:R : R)*k^+2*Num.sqrt e*r)*N X.
Proof.
move=> horiz normal pair diag bound diff traceQ.
have b0 : 0 <= beta by rewrite !mulr_ge0 ?sqr_ge0 ?inner_norm_nonnegative.
have mixed := @aer_mixed_lift_bound R n m S T Y (4*beta) (mulr_ge0 (ler0n _ 4) b0) pair.
have tang := @aer_lift_trace_error R n m S A L G0 alpha small major inv inv'
  Y Q beta d horiz commute diag b0 bound diff traceQ.
have tilt := @aer_lift_tilt_error R n m S T A L G0 alpha small major inv'
  Y Q beta commute diag b0 bound.
have sum := le_trans (lerD (lerD tang tilt) mixed) (aer_lift_sum (ON G0)).
rewrite (@aer_lift_split R n m S T Y normal) aer_tangent_block_trace aer_tangent_block_test.
have eqn (a b c g h i : R) : a - b + c - g + h + i = (a - g + i) - (b - h) + c by ring.
rewrite eqn.
apply: (le_trans _ sum); apply: (le_trans (ler_normD _ _)).
rewrite lerD2r; apply: (le_trans (ler_normD _ _)).
by rewrite normrN.
Qed.
End LiftEstimate.
