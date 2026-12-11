(** Giusti (2003), Theorem 10.15, pp. 368–369.
    The coercive Hilbert-space argument for the input solution
    operator at exponent two. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals topology num_normedtype pseudometric_normed_Zmodule normed_module ring.
From Federer Require Import InnerProductUP InnerProductLaws InnerNorm InnerMetric InnerNormedTopology
  InnerNormInequalities HilbertSpaceUP HilbertFunctionalUP HilbertFunctionalSealed Bilinear
  NormMetricScaleContinuity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CoerciveWeakSolution.
Variables (R : realType) (V : lmodType R).
Variables (B A : V -> V -> R).
Hypothesis hB : is_inner_product B.
Hypothesis hHilbert : is_hilbert_space hB.
Hypothesis hSymmetry : is_symmetric_bilinear A.
Local Notation hA := hSymmetry.1.
Variables (c M : R).
Hypothesis hc : 0 < c.
Hypothesis hBounds : forall u, c * B u u <= A u u <= M * B u u.
Local Notation NB := (inner_norm hB).
Local Notation TB := (inner_metric_space hB).

Local Lemma coercive_inner_product : is_inner_product A.
Proof.
constructor; [exact: hSymmetry.1 | exact: hSymmetry.2 | move=> u].
case: (eqVneq u 0)=> [->|hu].
  by rewrite (bil0l hA) ltxx.
have hb : 0 < B u u by rewrite (inner_positive hB u).
have ha := lt_le_trans (mulr_gt0 hc hb) (andP (hBounds u)).1.
by rewrite ha.
Qed.

Local Notation hAA := coercive_inner_product.
Local Notation NA := (inner_norm hAA).
Local Notation TA := (inner_metric_space hAA).

Local Lemma coercive_norm_lower u : Num.sqrt c * NB u <= NA u.
Proof.
have h := ler_wsqrtr (andP (hBounds u)).1.
by rewrite (@sqrtrM R _ _ (ltW hc)) -(inner_norm_sqr hB u) -(inner_norm_sqr hAA u) !sqrtr_sqr
  !(ger0_norm (inner_norm_nonnegative _ _)) in h.
Qed.

Local Lemma coercive_norm_upper u : NA u <= Num.sqrt (Num.max 1 M) * NB u.
Proof.
have hM : 0 <= Num.max 1 M by rewrite le_max ler01.
have hM' : M <= Num.max 1 M by rewrite le_max lexx orbT.
have h := ler_wsqrtr (le_trans (andP (hBounds u)).2
  (ler_wpM2r (inner_nonnegative hB u) hM')).
by rewrite (@sqrtrM R _ _ hM) -(inner_norm_sqr hB u) -(inner_norm_sqr hAA u) !sqrtr_sqr
  !(ger0_norm (inner_norm_nonnegative _ _)) in h.
Qed.

Lemma giusti_coercive_pairing_bound u v :
  `|A u v| <= Num.max 1 M * (NB u * NB v).
Proof.
pose K := Num.sqrt (Num.max 1 M).
have h := ler_pM (inner_norm_nonnegative hAA u) (inner_norm_nonnegative hAA v)
  (coercive_norm_upper u) (coercive_norm_upper v).
apply: le_trans (inner_cauchy hAA u v) _.
apply: le_trans h _.
have hEq : (K * NB u) * (K * NB v) = K^+2 * (NB u * NB v).
  by ring.
by rewrite hEq /K sqr_sqrtr ?le_max ?ler01.
Qed.

Local Lemma coercive_energy_complete : is_hilbert_space hAA.
Proof.
move=> F hF hCF.
pose G : set_system TB := F.
have hG : ProperFilter G := hF.
have hC : cauchy G.
  apply/cauchy_exP=> e he.
  have he' : 0 < Num.sqrt c * e by rewrite mulr_gt0 // sqrtr_gt0.
  have [v hv] := (@cauchyP R TA F hF).1 hCF _ he'.
  exists v; apply: (@filterS _ G hG _ _ _ hv)=> w.
  rewrite !ballEmdist=> hw.
  change (is_true (NA (v-w) < Num.sqrt c * e)) in hw.
  change (is_true (NB (v-w) < e)).
  move: (le_lt_trans (coercive_norm_lower (v-w)) hw).
  by rewrite ltr_pM2l // sqrtr_gt0.
have /cvg_ex [v hv] := hHilbert hG hC.
apply/cvg_ex; exists (v : TA).
apply: (proj2 (@fcvg_ballP R TA F hF (v : TA)))=> e he.
pose K := Num.sqrt (Num.max 1 M).
have hK : 0 < K by rewrite /K sqrtr_gt0 lt_max ltr01.
have he' : 0 < e / K by rewrite divr_gt0.
have hBall : F [set w : TA | @ball R TB v (e / K) w] := @fcvg_ball R TB G hG v hv (e / K) he'.
change (F [set w : TA | @ball R TA (v : TA) e w]).
refine (@filterS TA F hF
  [set w : TA | @ball R TB v (e / K) w]
  [set w : TA | @ball R TA (v : TA) e w] _ hBall).
move=> w.
rewrite !ballEmdist=> hw.
change (is_true (NB (v-w) < e / K)) in hw.
change (is_true (NA (v-w) < e)).
apply: le_lt_trans (coercive_norm_upper (v-w)) _.
have hCancel : K * (e/K) = e by rewrite mulrCA mulfV ?mulr1 // gt_eqF.
by rewrite -[ltRHS]hCancel ltr_pM2l.
Qed.

(** The Hilbert-space argument used at exponent two in Theorem 10.15.
    The energy defines an equivalent complete inner product and its
    representing vector solves the weak equation. *)
Theorem giusti_10_15_coercive_weak_solution (f : {linear V -> R^o}) (C : R) :
  0 <= C -> (forall v, `|f v| <= C * NB v) ->
  exists u : V, (forall v, A u v = f v) /\ c * NB u <= C /\
    forall w : V, (forall v, A w v = f v) -> w = u.
Proof.
move=> hC hf.
have hSqrtC : 0 < Num.sqrt c by rewrite sqrtr_gt0.
have hLip : 0 <= C / Num.sqrt c by rewrite divr_ge0 // ltW.
pose K := C / Num.sqrt c.
have hBound v : `|f v| <= K * NA v.
  apply: le_trans (hf v) _.
  have he := ler_wpM2l hLip (coercive_norm_lower v).
  by rewrite mulrA -[C / _ * _]mulrA mulVf ?gt_eqF // mulr1 in he.
have hCont : continuous (fun x : TA => (f x : R^o)).
  move=> x.
  have hFilter : Filter (nbhs x) := @nbhs_filter TA x.
  apply: (proj2 (@cvg_ballP R R^o TA (nbhs x) hFilter _ (f x)))=> e he.
  have hK : 0 < K + 1 by have h := ler_ltD hLip ltr01; rewrite addr0 in h.
  have hSmall : 0 < e / (K+1) by rewrite divr_gt0.
  have hNear : nbhs x (ball x (e/(K+1))) := near_ball x _ hSmall.
  apply: (filterS _ hNear)=> y.
  rewrite ballEmdist -ball_normE.
  change (is_true (NA (x-y) < e/(K+1)) -> is_true (`|f x-f y| < e)).
  move=> hy; rewrite -linearB.
  apply: le_lt_trans (hBound (x-y)) _.
  apply: le_lt_trans (ler_wpM2r (inner_norm_nonnegative hAA _) (_ : K <= K+1)) _.
    by rewrite lerDl.
  have hCancel : (K+1) * (e/(K+1)) = e by rewrite mulrCA mulfV ?mulr1 // gt_eqF.
  by rewrite -[ltRHS]hCancel ltr_pM2l.

pose u := @HilbertFunctional.vector R V A hAA coercive_energy_complete f hCont.
have hu v : A u v = f v.
  exact: esym (@HilbertFunctional.laws R V A hAA coercive_energy_complete f hCont v).
exists u; split; first exact hu.
split.
  have hLo : c * B u u <= f u by rewrite -hu; exact: (andP (hBounds u)).1.
  have hTest := le_trans hLo (le_trans (ler_norm (f u)) (hf u)).
  rewrite -(inner_norm_sqr hB u) in hTest.
  case: (eqVneq (NB u) 0)=> [->|hne]; first by rewrite mulr0.
  have hpos : 0 < NB u by rewrite lt_def hne inner_norm_nonnegative.
  by rewrite -(ler_pM2r hpos) -mulrA -expr2.
move=> w hw.
have hZero : A (w-u) (w-u) = 0 by rewrite (bilBl hA) hw hu subrr.
apply/eqP; by rewrite -subr_eq0 -(inner_self_eq0 hAA) hZero.
Qed.
End CoerciveWeakSolution.
