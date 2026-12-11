(** Giusti (2003), section 3.4, Theorem 3.12, for the quadratic
    half-ball estimates in (10.22). Start at the slightly smaller
    exponent if necessary, iterate the subcritical embeddings on
    concentric half-balls, and apply the supercritical embedding
    to each surviving derivative. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions
  InnerNorm InnerMetric NormDifferentialUP NormClassOneUP FiniteCoordinates SymmetricMultiIndices
  MeasureUP MeasureRestriction MeasureAlmostUP TotalScalarLpUP TotalScalarLpFiniteSeminorm RealPower.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation.
From Giusti2003 Require Import BoundaryWeakDerivativeRestriction BoundaryRoundPatchMeasure.
From Giusti2003 Require Import BoundaryReflectionLipschitzWeak BoundaryMultiindexSuccessor
  SobolevFiniteMassEmbedding SobolevEmbeddingExponents SobolevFiniteEmbeddingIteration
  BoundaryHalfBallEmbedding BoundaryHalfBallMorrey.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryQuadraticSobolevEmbedding.
Variables (R : realType) (n : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation E := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hm := (@euclidean_lebesgue_is_measure R m).
Local Notation U t := [set x : E | NX x < t /\ 0 < x ord0].
Local Notation mu W := (measure_restrict Leb W).
Local Notation hM W := (measure_restrict_is_measure hm W).
Local Notation hU t ht := (@giusti_3_4_open_upper_interior R n t ht).
Local Notation next a i := (giusti_10_22_successor_multiindex a i).
Local Notation d i := (gt_one_coordinate_multiindex i).
Local Notation p := (@giusti_3_12_quadratic_embedding_exponent R m).
Local Notation l := m./2.
Variables (r a : R).
Hypotheses (hr : 0 < r) (ha : 0 < a) (ha1 : a < 1).
Local Notation radius j := (a^+j*r).
Local Notation L t W f := (total_scalar_lp (mu W) t%:E f).
Local Notation N t W f := (finite_total_scalar_lp_norm (mu W) t%:E f).

Theorem giusti_3_12_half_ball_quadratic_embedding :
  exists c0 c1 : R, 0 <= c0 /\ 0 <= c1 /\
  forall (k : nat) (F : forall q, symmetric_indices m q -> X -> R) b,
    0 <= b ->
    (forall q (alpha : symmetric_indices m q), (q <= k)%N ->
      L 2 (U r) (@F q alpha) /\ N 2 (U r) (@F q alpha) <= b) ->
    (forall q (alpha : symmetric_indices m q) i, (q < k)%N ->
      has_weak_derivative (hU r hr) (d i) (@F q alpha) (@F q.+1 (next alpha i))) ->
    forall q (alpha : symmetric_indices m q), (q+l < k)%N ->
      exists v : X -> R^o,
        measure_almost_everywhere (mu (U (radius l.+1))) [set x : E | v x=@F q alpha x] /\
        norm_class_zero NX NS setT v /\ (forall x, `|v x| <= c0*b) /\
        (forall x y, `|v x-v y| <= (c1*b)*real_power (NX (x-y)) (1-m%:R / (p l))).
Proof.
have hm0 : (0 < m)%N by [].
have hRad j : 0 < radius j by rewrite mulr_gt0 ?exprn_gt0.
have hRadD j : radius j.+1 < radius j.
  have e : radius j.+1 = a*radius j by rewrite exprS -mulrA.
  by rewrite e -{2}[radius j]mul1r (ltr_pM2r (hRad j)).
have hRadR j : radius j <= r.
  have h := @ler_wpM2r R r (ltW hr) _ _ (@exprn_ile1 R j a (ltW ha) (ltW ha1)).
  by rewrite mul1r in h.
have hUT j : U (radius j) `<=` U r.
  by move=> x [hx hPos]; split=> //; exact: lt_le_trans hx (hRadR j).
have hP j : 1 < p j := @giusti_3_12_exponent_above_one R m hm0 j.
have hP0 : p 0%N <= 2 := @giusti_3_12_initial_exponent R m.
have [_ hPl] := @giusti_3_12_terminal_exponent R m hm0.
have hExists j : exists c : R, 0 <= c /\
  ((j < l)%N -> forall (u : X -> R) (w : 'I_m -> X -> R) b,
    L (p j) (U (radius j)) u -> N (p j) (U (radius j)) u <= b ->
    (forall i, L (p j) (U (radius j)) (w i) /\ N (p j) (U (radius j)) (w i) <= b /\
      has_weak_derivative (hU (radius j) (hRad j)) (d i) u (w i)) ->
    L (p j.+1) (U (radius j.+1)) u /\ N (p j.+1) (U (radius j.+1)) u <= c*b).
  case: (ltnP j l)=> hj; last by exists 0; split=> //; rewrite (leq_gtF hj).
  have [n0 hn0] : exists n0, n=n0.+1.
    case eN : n=> [|n0]; last by exists n0.
    by move: hj; rewrite eN ltn0.
  have hmN : (0 < n0.+2)%N by [].
  have hjN : (j < n0.+2./2)%N by move: hj; rewrite hn0.
  have [hjM eqPj] := @giusti_3_12_subcritical_step R n0.+2 hmN j hjN.
  pose pj := @giusti_3_12_quadratic_embedding_exponent R n0.+2 j.
  have hpj := @giusti_3_12_exponent_above_one R n0.+2 hmN j.
  have [c [hc hE]] := @giusti_3_11_half_ball_subcritical R n0 (radius j.+1) (radius j)
    pj (hRad j.+1) (hRadD j) hpj hjM.
  exists c; rewrite hn0; split=> // _ u w b hu hb hw.
  have e0 : lt_trans (hRad j.+1) (hRadD j) = hRad j := Prop_irrelevance _ _.
  by rewrite eqPj; apply: hE hu hb _; rewrite e0.
have [C hC] := choice hExists.
have [c0 [c1 [hc0 [hc1 hSuper]]]] := @giusti_3_11_half_ball_morrey R n
  (radius l.+1) (radius l) (p l) (hRad l.+1) (hRadD l) hPl.
have eU : [set x : E | 0 < @coordinate_head R n x] `&` [set x : E | NX x < r] = U r.
  by apply/seteqP; split=> x [hx hy]; split.
have [_ [_ [mass [hm0R hmE]]]] := @giusti_10_3_round_half_patch_measure R n r hr.
rewrite eU in hmE.
pose A := 1+real_power mass ((p 0%N)^-1-(2:R)^-1).
pose P := @giusti_3_12_iteration_factor R C l.
have hP1 : 0 <= P := @giusti_3_12_iteration_factor_nonnegative R C (fun j => (hC j).1) l.
have hA' : 0 <= A by rewrite /A addr_ge0 ?ler01 ?real_power_nonnegative.
exists (c0*P*A),(c1*P*A); split; first exact: mulr_ge0 (mulr_ge0 hc0 hP1) hA'.
split; first exact: mulr_ge0 (mulr_ge0 hc1 hP1) hA'.
move=> k F b hb hF hWT q alpha hq.
have hBase j (beta : symmetric_indices m j) : (j <= k)%N ->
    L (p 0%N) (U (radius 0%N)) (@F j beta) /\ N (p 0%N) (U (radius 0%N)) (@F j beta) <= A*b.
  move=> hj; rewrite expr0 mul1r.
  have [hf hB] := @hF j beta hj.
  have hPow0 : 0 <= real_power mass ((p 0%N)^-1-(2:R)^-1) := real_power_nonnegative _ _.
  have hA1 : 1 <= A.
    have h := lerD (lexx (1:R)) hPow0.
    by rewrite addr0 in h.
  case: (ltP (p 0%N) 2)=> hp02.
  - have [hL hLB] := @giusti_3_4_finite_mass_lp_inclusion R E (mu (U r)) (hM (U r)) (@F j beta)
      mass (p 0%N) 2 hm0R hmE (ltW (hP 0%N)) hp02 hf.
    split=> //; apply: le_trans hLB (le_trans (@ler_wpM2l R _ hPow0 _ _ hB) _).
    have hP2 : real_power mass ((p 0%N)^-1-(2:R)^-1) <= A.
      have h := lerD (ltW (@ltr01 R)) (lexx (real_power mass ((p 0%N)^-1-(2:R)^-1))).
      by rewrite add0r in h.
    exact: (@ler_wpM2r R b hb _ _ hP2).
  have e : p 0%N = 2 by apply/eqP; rewrite eq_le hP0 hp02.
  by rewrite e; split=> //; apply: le_trans hB _; rewrite -{1}[b]mul1r; exact: (@ler_wpM2r R b hb _ _ hA1).
have hWeak j q0 (beta : symmetric_indices m q0) i : (q0 < k)%N ->
    has_weak_derivative (hU (radius j) (hRad j)) (d i) (@F q0 beta) (@F q0.+1 (next beta i)).
  move=> hq0.
  exact: (@giusti_10_3_weak_derivative_restrict R m (U (radius j)) (U r)
    (hU (radius j) (hRad j)) (hU r hr) (hUT j) 1%N (d i) _ _ (@hWT q0 beta i hq0)).
have hIt := @giusti_3_12_finite_embedding_iteration R m (fun j => U (radius j))
  (fun j => mu (U (radius j))) p C k l (fun j => hU (radius j) (hRad j)) F hWeak
  (fun j => (hC j).2) (A*b) hBase.
have [hMain hBMain] := @hIt l q alpha (leqnn _) (ltnW hq).
have hNext : (q.+1+l <= k)%N by rewrite addSn.
have eOpen : hU (radius l) (lt_trans (hRad l.+1) (hRadD l)) = hU (radius l) (hRad l).
  have e0 : lt_trans (hRad l.+1) (hRadD l) = hRad l by exact: Prop_irrelevance.
  by rewrite e0.
have [v [hvAE [hvC [hvB hvH]]]] := @hSuper (@F q alpha) (fun i => @F q.+1 (next alpha i))
  (P*(A*b)) hMain hBMain (fun i => let hI := @hIt l q.+1 (next alpha i) (leqnn _) hNext in
    conj hI.1 (conj hI.2 (eq_ind_r (fun h => has_weak_derivative h (d i) (@F q alpha) (@F q.+1 (next alpha i)))
      (@hWeak l q alpha i (leq_ltn_trans (leq_addr l q) hq)) eOpen))).
exists v; split=> //; split=> //; split.
- move=> x; have e : c0*(P*(A*b))=c0*P*A*b by rewrite !mulrA.
  by rewrite -e; exact: hvB.
move=> x y; have e : c1*(P*(A*b))=c1*P*A*b by rewrite !mulrA.
by rewrite -e; exact: hvH.
Qed.
End BoundaryQuadraticSobolevEmbedding.
