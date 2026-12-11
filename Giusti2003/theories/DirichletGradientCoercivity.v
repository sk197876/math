(** Giusti (2003), section 10.2, equation (10.32), and
    section 10.4. The coercivity bound on compact smooth
    gradients passes to their Hilbert closure. Apply the
    variational existence theorem on that closed space. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals topology num_normedtype normed_module ring.
From Federer Require Import Bilinear InnerProductUP InnerNorm InnerNormInequalities
  HilbertFormCompactness RealNormUP NormMetric Hom
  NormBoundedBilinearUP BoundedBilinearContinuity ScalarNormExtendedEmbedding
  LinearSubspaceRepresentationUP SubspaceCarrier InnerProductRestriction InnerRestrictedNorm HilbertSpaceUP.
From Giusti2003 Require Import HilbertGradientClosure GradientClosureSolution.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletGradientCoercivity.
Variables (R : realType) (V E : lmodType R).
Variable B : V -> V -> R.
Hypothesis hB : is_inner_product B.
Variable D : {linear E -> V}.
Local Notation N := (inner_norm hB).
Local Notation hN := (inner_norm_real_norm hB).
Local Notation T := (real_norm_metric_space hN).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation ST := (real_norm_metric_space GS).
Local Notation closure := (@giusti_gradient_closure R V E B hB D).
Local Notation G := (subspace_space closure).
Local Notation inc := (@subspace_val R V closure).
Local Notation B0 := (@restricted_inner_product R V B closure).
Variable A : V -> V -> R.
Variable c : R.
Hypotheses (hA : is_symmetric_bilinear A) (hc : 0 < c).
Local Notation A0 := (fun x y : G => A (inc x) (inc y)).

Theorem giusti_10_32_closure_coercivity (M : R) :
  0 <= M -> (forall u v, `|A u v| <= M*N u*N v) ->
  (forall phi, c*B (D phi) (D phi) <= A (D phi) (D phi)) ->
  forall u : G, c*B0 u u <= A0 u u <= M*B0 u u.
Proof.
move=> hM hUp hLow.
pose P x y := A x y-c*B x y.
have hPS : norm_bounded_bilinear N N NS P.
  split.
  - split.
    + move=> y a x w; rewrite /P (hA.1).1 (inner_bilinear hB).1.
      change (a*A x y+A w y-c*(a*B x y+B w y) =
        a*(A x y-c*B x y)+(A w y-c*B w y)).
      ring.
    move=> x a y w; rewrite /P (hA.1).2 (inner_bilinear hB).2.
    change (a*A x y+A x w-c*(a*B x y+B x w) =
        a*(A x y-c*B x y)+(A x w-c*B x w)).
    ring.
  exists (M+c); split; first exact: addr_ge0 hM (ltW hc).
  move=> x y; rewrite /P.
  have h := ler_normD (A x y) (-(c*B x y)).
  rewrite normrN normrM (ger0_norm (ltW hc)) in h.
  apply: le_trans h _.
  have e : (M+c)*(N x*N y)=M*N x*N y+c*(N x*N y) by ring.
  rewrite e; apply: lerD (hUp x y) _.
  exact: (@ler_wpM2l R c (ltW hc) _ _ (inner_cauchy hB x y)).
have hId : continuous (fun x : T => x) by move=> x U hU.
have hPc : continuous (fun x : T => (P x x : ST)).
  exact: (@bounded_bilinear_continuous_factors R V V R^o N N NS hN hN GS P hPS T idfun idfun
    hId hId).
pose C := [set x : T | c*B x x <= A x x].
pose S := [set z : ST | 0 <= z].
have hSC : closed S.
  rewrite -openC openE=> z hz.
  have hNeg : z < 0 by rewrite ltNge; exact: (introT negP hz).
  apply: (proj2 (metricType_numDomainType.nbhs_mdistP z _)).
  have hPos : (0 : R) < -(z : R) by rewrite oppr_gt0.
  exists (-(z : R)); first exact: hPos.
  move=> y hy hy0.
  change (is_true (`| (z : R)-(y : R) | < -(z : R))) in hy.
  change (is_true (0 <= (y : R))) in hy0.
  have hy1 := ler_norm ((y : R)-(z : R)).
  have eN : `| (y : R)-(z : R) | = `| (z : R)-(y : R) |.
    by rewrite -(opprB (z : R) (y : R)) normrN.
  rewrite eN in hy1.
  have h := le_lt_trans hy1 hy.
  move: h; by rewrite ltrBlDr addNr ltNge hy0.
have hClosed : closed C.
  have eC : C=(fun x : T => (P x x : ST)) @^-1` S.
    by apply/seteqP; split=> x; rewrite /C /P /S /= subr_ge0.
  rewrite eC; exact: (continuous_closedP _).1 hPc S hSC.
move=> u; apply/andP; split.
- have hU := @subspace_valP R V closure u.
  rewrite /closure /giusti_gradient_closure /= in hU.
  have hSub : [set w : T | exists e, D e=w] `<=` C by move=> x [phi <-]; exact: hLow.
  have hUC := @closureS T _ _ hSub _ hU.
  by rewrite -(proj1 (closure_id C) hClosed) in hUC.
have hUse := le_trans (ler_norm (A0 u u)) (hUp (inc u) (inc u)).
have eB : B0 u u = N (inc u)*N (inc u).
  by rewrite -expr2 (inner_norm_sqr hB).
by rewrite eB mulrA.
Qed.

Theorem giusti_10_32_solution_on_closed_gradients (L : Hom E R^o) (M C : R) :
  is_hilbert_space hB ->
  0 <= M -> (forall u v, `|A u v| <= M*N u*N v) ->
  (forall phi, c*B (D phi) (D phi) <= A (D phi) (D phi)) ->
  0 <= C -> (forall phi, `|L phi| <= C*N (D phi)) ->
  exists u : G, (forall phi, A (inc u) (D phi)=L phi) /\ c*N (inc u) <= C.
Proof.
move=> hHilb hM hUp hLow hC hL.
have hSym : is_symmetric_bilinear A0.
  split; last by move=> x y; exact: hA.2.
  split.
  - by move=> y a x w; rewrite !linearP (hA.1).1.
  by move=> x a y w; rewrite !linearP (hA.1).2.
have [u [hU [hN0 _]]] := @giusti_10_15_solution_on_gradient_closure R V E B hB D A0 L c M C
  hHilb hSym hc (@giusti_10_32_closure_coercivity M hM hUp hLow) hC hL.
exists u; split.
- move=> phi; have h := hU phi.
  by rewrite /A0 giusti_gradient_test_liftE in h.
by rewrite restricted_inner_normE in hN0.
Qed.
End DirichletGradientCoercivity.
