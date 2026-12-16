(** OpenAI (2026), Lemma 2.2, blueprint lt:new-lift.
    The Hilbert–Schmidt norm of the mixed block and its trace estimate. *)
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

From OpenAI2026aer Require Import LiftBlocks.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section LiftMixed.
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

(** Source for [aer_horizontal_pairing]: blueprint lt:new-lift,
    eq:lt:lift:mixed. Only the horizontal basis vectors contribute
    when the second operator vanishes on the normal space. *)
Lemma aer_horizontal_pairing (Y L : H) (u : 'I_m -> V) :
  (forall v, L (P S v) = L v) -> P S = frame_projector hB u ->
  IP Y L = \sum_i B (Y (u i)) (L (u i)).
Proof.
move=> fixed frame.
have pair x y : B (Y x) y = B x (adj Y y).
  by rewrite (inner_symmetric hB x) aer_adjoint_pairing (inner_symmetric hB).
have agree v : hom_comp (adj Y) L (P S v) = hom_comp (adj Y) L v.
  by rewrite !hom_compE fixed.
rewrite (aer_pairing_trace L pair) (aer_horizontal_trace agree frame).
by apply: eq_bigr=> i _; rewrite hom_compE aer_adjoint_pairing (inner_symmetric hB).
Qed.

(** Source for [aer_horizontal_hilbert_bound]: blueprint st:notation,
    applied in lt:new-lift, eq:lt:lift:mixed. *)
Lemma aer_horizontal_hilbert_bound (Y : H) (K : R) :
  0 <= K -> (forall v, Y (P S v) = Y v) ->
  (forall a, P S a = a -> N a = 1 -> N (Y a) <= K) ->
  hom_norm hB hB basis Y <= Num.sqrt (m%:R : R) * K.
Proof.
move=> k0 fixed bound.
have [u [b [orthu frame fixu _ _]]] := aer_tilt_eigenframe S S.
have square : (hom_norm hB hB basis Y)^+2 <= m%:R * K^+2.
  have many : \sum_(i < m) K^+2 = m%:R*K^+2 by rewrite sumr_const card_ord mulr_natl.
  rewrite inner_norm_sqr (aer_horizontal_pairing Y fixed frame) -many.
  apply: ler_sum=> i _; rewrite -(inner_norm_sqr hB).
  have unit : N (u i) = 1.
    by apply: inner_norm_value; rewrite ?ler01 // orthu eqxx expr1n.
  by rewrite (ler_sqr (inner_norm_nonnegative hB _) k0); exact: (@bound _ (fixu i) unit).
have root := ler_wsqrtr square.
by rewrite sqrtr_sqr (ger0_norm (inner_norm_nonnegative hIP _))
  sqrtrM ?ler0n // sqrtr_sqr (ger0_norm k0) in root.
Qed.
(** Source for [aer_normal_test]: blueprint lt:new-lift,
    eq:lt:lift:mixed. Test against the normal component itself. *)
Lemma aer_normal_test (v : V) K :
  0 <= K -> (forall w, P S w = 0 -> `|B v w| <= K * N w) ->
  N (perp S v) <= K.
Proof.
move=> k0 bound.
have n0 : P S (perp S v) = 0.
  by rewrite aer_perpendicularE (linB (hom_linear (P S)))
    (orthogonal_projector_idempotent hs) subrr.
have pair : B v (perp S v) = (N (perp S v))^+2.
  by rewrite inner_norm_sqr aer_perpendicular_symmetric aer_perpendicular_idempotent.
have le := @bound _ n0.
rewrite pair (ger0_norm (sqr_ge0 _)) expr2 in le.
case: (ltP 0 (N (perp S v)))=> h.
- by rewrite -(ler_pM2r h).
exact: le_trans h k0.
Qed.

(** Source for [aer_mixed_lift_bound]: blueprint lt:new-lift,
    eq:lt:lift:mixed. Contract the normal part of the symmetric
    differential on the tangent space with the mixed block. *)
Theorem aer_mixed_lift_bound (Y : H) (K : R) :
  0 <= K -> (forall a v, P S a = a -> N a = 1 -> P S v = 0 ->
    `|B (Y a) v + B a (Y v)| <= K * N v) ->
  `|IP (Y + adj Y) M| <= Num.sqrt (m%:R : R) * K * Num.sqrt (aer_tilt S T).
Proof.
move=> k0 pair.
pose Z := Y + adj Y.
pose W := hom_comp (perp S) (hom_comp Z (P S)).
have same v : W (P S v) = W v.
  by rewrite /W !hom_compE (orthogonal_projector_idempotent hs).
have norm : hom_norm hB hB basis W <= Num.sqrt (m%:R : R) * K.
  apply: (aer_horizontal_hilbert_bound k0 same)=> a fa unit.
  rewrite /W !hom_compE fa.
  apply: (aer_normal_test k0)=> v nv.
  by rewrite /Z (linD (hom_eval_linear _)) (bilDl hb) aer_adjoint_pairing;
    exact: (@pair a v fa unit nv).
have [u [b [_ frame fixed _ _]]] := aer_tilt_eigenframe S T.
have mfix v : M (P S v) = M v.
  by rewrite /aer_mixed_operator !hom_compE (orthogonal_projector_idempotent hs).
have eqn : IP (Y + adj Y) M = IP W M.
  rewrite !(aer_horizontal_pairing _ mfix frame).
  apply: eq_bigr=> i _; rewrite /W !hom_compE fixed aer_perpendicular_symmetric.
  by rewrite aer_perpendicular_idempotent.
have mixed := ler_wsqrtr (aer_mixed_trace S T).2.
rewrite sqrtr_sqr (ger0_norm (inner_norm_nonnegative hIP _)) in mixed.
rewrite eqn; apply: (le_trans (inner_cauchy hIP W M)).
exact: ler_pM (inner_norm_nonnegative hIP W) (inner_norm_nonnegative hIP M) norm mixed.
Qed.
End LiftMixed.
