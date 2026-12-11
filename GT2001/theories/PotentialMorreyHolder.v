(** Gilbarg and Trudinger (2001), Theorem 7.17, p. 164.
    Compare the two values on a ball whose radius is bounded by
    their distance. This is the interior Hölder estimate following
    the mean comparison (7.42). *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct Hom
  InnerNorm InnerNormInequalities InnerMetric RealNormUP NormMetric HilbertFormCompactness
  NormDifferentialUP NormClassOneUP EuclideanLebesgueDimensions EuclideanLebesgueBoxes EuclideanBallVolume
  MeasureUP MeasureRestriction MeasureBasic RealPower RealPowerContinuity
  FunctionLatticeSeminormUP TotalScalarLpUP TotalScalarLpFiniteSeminorm.
From GT2001 Require Import PotentialMorreyScale PotentialMorreyLocal PotentialMorreyMollification
  MollificationLpRestriction SobolevClassicalGradient.
From Federer Require Import ConjugateExponents.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MorreyHolder.
Variables (R : realType) (n : nat) (p : R).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hX).
Local Notation X := (R_n R n).
Local Notation T := (inner_metric_space hX).
Local Notation XT := (real_norm_metric_space (inner_norm_real_norm hX)).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hm := (@euclidean_lebesgue_is_measure R n).
Local Notation omega := (@euclidean_unit_ball_volume R n).
Local Notation B a r := [set x : T | NX (x-a) < r].
Local Notation K a r := [set x : XT | NX (x-a) <= r].
Local Notation mu a r := (measure_restrict Leb (B a r)).
Local Notation hMu a r := (measure_restrict_is_measure hm (B a r)).
Local Notation L a r := (total_scalar_lp (mu a r) p%:E).
Local Notation N a r := (finite_total_scalar_lp_norm (mu a r) p%:E).
Local Notation q := (finite_conjugate_exponent p).
Local Notation gamma := (1-n%:R/p).
Local Notation eta := (n%:R+(1-n%:R)*q).
Local Notation C := ((2:R)^+n/(n%:R*omega)).
Local Notation factor := (real_power ((n%:R*omega)*eta^-1) q^-1).

Theorem gt_7_17_ball_class_one_holder :
  (0 < n)%N -> n%:R < p ->
  exists M : R, 0 <= M /\ forall (a : T) (r : R) (O : set X)
    (u : X -> R^o) (D : X -> Hom X R^o),
    0 < r -> K a r `<=` O -> (forall z, O z -> norm_domain_interior NX O z) ->
    is_norm_class_one_field NX NS O u D ->
    forall x y, B a (r/2) x -> B a (r/2) y ->
      `|u x-u y| <= M*real_power (NX (x-y)) gamma*N a r (fun z => NX (gt_classical_gradient D z)).
Proof.
move=> hn hp.
have [hq [hg _]] := @gt_7_17_kernel_exponent R n p hn hp.
have hp1 : 1 <= p by apply: le_trans _ (ltW hp); rewrite ler1n.
have hC0 : 0 <= C := divr_ge0 (exprn_ge0 _ (ler0n R 2))
  (mulr_ge0 (ler0n R n) (ltW (euclidean_unit_ball_volumeE R n).2)).
pose c := 2*C*factor.
have hc : 0 <= c := mulr_ge0 (mulr_ge0 (ler0n R 2) hC0) (real_power_nonnegative _ _).
exists (c*real_power 4 gamma); split; first exact: mulr_ge0 hc (real_power_nonnegative _ _).
move=> a r O u D hr hKO hO hD x y hx hy.
pose f z := NX (gt_classical_gradient D z).
have [hF hOsc] := @gt_7_17_local_class_one_ball_oscillation R n p r a O hO u D hn hp hr hKO hD.
have hN0 : 0 <= N a r f := function_seminorm_nonnegative (finite_total_scalar_lp_norm_laws (hMu a r) p%:E) hF.
case: (eqVneq x y)=> [->|hxy].
- rewrite subrr normr0.
  exact: mulr_ge0 (mulr_ge0 (mulr_ge0 hc (real_power_nonnegative _ _)) (real_power_nonnegative _ _)) hN0.
pose d := NX (x-y).
have hd : 0 < d by rewrite /d lt_neqAle inner_norm_nonnegative andbT eq_sym inner_norm_eq0 subr_eq0.
have hUse (b : T) (s : R) : 0 < s -> s <= 4*d -> K b s `<=` K a r ->
    B b s `<=` B a r -> B b s x -> B b s y ->
    `|u x-u y| <= c*real_power 4 gamma*real_power d gamma*N a r f.
  move=> hs hScale hK hSub hx' hy'.
  have [_ hOscS] := @gt_7_17_local_class_one_ball_oscillation R n p s b O hO u D hn hp hs
    (subset_trans hK hKO) hD.
  have hB := @gt_ball_lebesgue_measurable R n b s.
  have hMB := @measure_restrict_measurable R T Leb (B a r) (B b s) hB.
  have eMu : measure_restrict (mu a r) (B b s) = mu b s.
    apply: funext=> E; rewrite /measure_restrict.
    congr (Leb _); apply/seteqP; split; first by move=> z [_ hz].
    by move=> z [hz hE]; split; [exact: hSub|split].
  have [hFS hN] := @gt_7_2_restriction_lp_bound R T (mu a r) (hMu a r) p hp1 (B b s) hMB f hF.
  rewrite eMu in hFS hN.
  have hNS0 : 0 <= N b s f := function_seminorm_nonnegative (finite_total_scalar_lp_norm_laws (hMu b s) p%:E) hFS.
  have hPower := real_power_monotone (ltW hs) hScale hg.
  have hProd := ler_pM (real_power_nonnegative s gamma) hNS0 hPower hN.
  have h := @ler_wpM2l R c hc _ _ hProd.
  have eW : real_power (4*d) gamma = real_power 4 gamma*real_power d gamma :=
    @real_power_product R 4 d gamma (ler0n R 4) (ltW hd).
  rewrite eW in h.
  have eL : c*(real_power s gamma*N b s f) = c*real_power s gamma*N b s f by ring.
  have eR : c*((real_power 4 gamma*real_power d gamma)*N a r f) =
      c*real_power 4 gamma*real_power d gamma*N a r f by ring.
  rewrite eL eR in h.
  exact: le_trans (hOscS x y hx' hy') h.
have hHalf : r/2 < r by lra.
case: (ltP d (r/4))=> hNear.
- have hK : K x (2*d) `<=` K a r.
    move=> z hz.
    have e : z-a=(z-x)+(x-a) by rewrite addrA subrK.
    change (is_true (NX (z-a) <= r)).
    rewrite e; apply: le_trans (inner_norm_triangle hX _ _) _.
    have h := lerD hz (ltW hx).
    apply: le_trans h _; lra.
  have hSub : B x (2*d) `<=` B a r.
    move=> z hz.
    change (is_true (NX (z-a) < r)).
    have e : z-a=(z-x)+(x-a) by rewrite addrA subrK.
    rewrite e; apply: le_lt_trans (inner_norm_triangle hX _ _) _.
    have h := ltrD hz hx; apply: lt_le_trans h _; lra.
  apply: (hUse x (2*d))=> //; try lra.
  - change (is_true (NX (x-x) < 2*d)); rewrite subrr inner_norm0; lra.
  change (is_true (NX (y-x) < 2*d)); rewrite -opprB inner_normN -/d; lra.
apply: (hUse a r)=> //.
- lra.
- exact: lt_trans hx hHalf.
exact: lt_trans hy hHalf.
Qed.
End MorreyHolder.
