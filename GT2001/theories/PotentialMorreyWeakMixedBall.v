(** Gilbarg and Trudinger (2001), Theorem 7.26(ii).
    Exhaust a ball by the concentric balls of the mixed-exponent
    local estimate to obtain the corresponding essential bound. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets cardinality reals constructive_ereal ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  EuclideanLebesgueDimensions EuclideanBallVolume RealNormUP NormMetric InnerNormedTopology
  RealPower MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic RestrictedAlmostEverywhere
  MeasureEssentialNormComparison AdmissibleDeformationRectifiableRestriction ConjugateExponents TotalScalarLpUP TotalScalarLpFiniteSeminorm
  FunctionLatticeSeminormUP MeasureLpInfinityInterval MeasureLpNorm MeasureExponentDomain
  PositiveFiniteLpStrictOrder TotalScalarLpClosure TotalScalarLpLattice TotalScalarLpNormOrder
  MeasureSplit MeasurableTotalBasic.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation SobolevGradientLength PotentialMorreyScale
  MollificationUniformLp.
From GT2001 Require Import PotentialMorreyMollification.
From GT2001 Require Import PotentialMorreyWeakMixedLocal.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section Ball.
Variables (R : realType) (n : nat).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm hX).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hm := (@euclidean_lebesgue_is_measure R n).
Local Notation omega := (@euclidean_unit_ball_volume R n).
Variables (c : T) (p r t : R).
Local Notation B a := [set x : T | NX (x-c) < a].
Local Notation mu a := (measure_restrict Leb (B a)).
Local Notation hM a := (measure_restrict_is_measure hm (B a)).
Local Notation L a t := (total_scalar_lp (mu a) t%:E).
Local Notation N a t := (finite_total_scalar_lp_norm (mu a) t%:E).
Local Notation U := (B r).
Local Notation hU := (@gt_ball_norm_domain_interior R n c r).
Local Notation m s := (omega*s^+n).
Local Notation q := (finite_conjugate_exponent p).
Local Notation eta := (n%:R+(1-n%:R)*q).
Local Notation gamma := (1-n%:R/p).
Local Notation C := ((2:R)^+n/(n%:R*omega)).
Local Notation factor := (real_power ((n%:R*omega)*eta^-1) q^-1).
Local Notation q0 := (finite_conjugate_exponent t).
Local Notation a := (real_power (m r) q0^-1/m (r/2)).
Local Notation b := ((2*C*factor)*real_power r gamma).
Variables (f : X -> R) (w : 'I_n -> X -> R).
Local Notation W x := ([ffun j => w j x] : X).
Local Notation ell := (fun x : X => NX (W x)).
Local Notation K := (a*N r t f + b*N r p ell).

Theorem gt_7_26_weak_ball_mixed_essential_value_bound :
  (0 < n)%N -> n%:R < p -> 1 < t -> 0 < r -> L r t f ->
  (forall j, L r p (w j) /\ @has_weak_derivative R n U hU 1%N
    (gt_one_coordinate_multiindex j) f (w j)) ->
  measure_almost_everywhere (mu r) [set x | `|f x| <= K] /\
  total_scalar_lp (mu r) +oo f /\ finite_total_scalar_lp_norm (mu r) +oo f <= K.
Proof.
move=> hn hp ht hr hf hw.
have hp1 : 1 < p by apply: le_lt_trans _ hp; rewrite ler1n.
have hW j : L r p (fun x => W x j).
  have e : (fun x => W x j) = w j by apply: funext=> x; rewrite ffunE.
  by rewrite e; exact: (hw j).1.
have hell : L r p ell := @gt_sobolev_gradient_length_lp R T n (mu r) (hM r) p (ltW hp1) _ hW.
have hOmega := (euclidean_unit_ball_volumeE R n).2.
have hm0 s : 0 < s -> 0 < m s by move=> hs; rewrite mulr_gt0 ?exprn_gt0.
have hMono (v z : R) : 0 <= v -> v <= z -> m v <= m z.
  move=> hv hz; apply: (@ler_wpM2l R omega (ltW hOmega)).
  by rewrite (@ler_pXn2r R n hn v z hv (le_trans hv hz)).
have hHalf : 0 < r/2 by rewrite divr_gt0 ?ltr0n.
have [hq [hGamma _]] := @gt_7_17_kernel_exponent R n p hn hp.
have hQ : 0 < q0^-1 by rewrite invr_gt0; exact: lt_trans ltr01 (finite_conjugate_exponent_strict ht).
have hC0 : 0 <= C by rewrite divr_ge0 ?exprn_ge0 ?mulr_ge0 ?ler0n ?ltW.
have hTwo0 : (0 : R) <= 2 by rewrite ler0n.
have hC : 0 <= 2*C*factor := mulr_ge0 (mulr_ge0 hTwo0 hC0) (real_power_nonnegative _ _).
have ha : 0 <= a by rewrite divr_ge0 ?real_power_nonnegative // ltW ?hm0.
have hb : 0 <= b := mulr_ge0 hC (real_power_nonnegative _ _).
have hfN := function_seminorm_nonnegative (finite_total_scalar_lp_norm_laws (hM r) t%:E) hf.
have hG := function_seminorm_nonnegative (finite_total_scalar_lp_norm_laws (hM r) p%:E) hell.
have hK : 0 <= K := addr_ge0 (mulr_ge0 ha hfN) (mulr_ge0 hb hG).
have hAC s : r/2 <= s -> s < r ->
    (real_power (m s) q0^-1/m s)*N s t f + (2*C*factor)*real_power s gamma*N s p ell <= K.
  move=> hr2 hs.
  have hs0 : 0 < s := lt_le_trans hHalf hr2.
  have hMs := hm0 s hs0.
  have hmSU : m s \in [pred x in GRing.unit | 0 < x] by rewrite inE unitfE gt_eqF.
  have hmHalfU : m (r/2) \in [pred x in GRing.unit | 0 < x].
    by rewrite inE unitfE gt_eqF ?hm0.
  have hInv : (m s)^-1 <= (m (r/2))^-1.
    by rewrite (ler_pV2 hmSU hmHalfU); exact: hMono (r/2) s (ltW hHalf) hr2.
  have hMo := @real_power_monotone R (m s) (m r) q0^-1
    (ltW hMs) (hMono s r (ltW hs0) (ltW hs)) hQ.
  have hPos : 0 <= (m s)^-1 by rewrite invr_ge0 ltW.
  have hA : real_power (m s) q0^-1/m s <= a.
    apply: le_trans (@ler_wpM2r R (m s)^-1 hPos _ _ hMo) _.
    exact: (@ler_wpM2l R _ (real_power_nonnegative (m r) q0^-1) _ _ hInv).
  have hB : (2*C*factor)*real_power s gamma <= b.
    exact: (@ler_wpM2l R _ hC _ _
      (@real_power_monotone R s r gamma (ltW hs0) (ltW hs) hGamma)).
  have [hfS hF] := @gt_ball_lp_restriction R n c t s r f (ltW ht) (ltW hs) hf.
  have [hgS hL] := @gt_ball_lp_restriction R n c p s r ell (ltW hp1) (ltW hs) hell.
  have hfS0 := function_seminorm_nonnegative (finite_total_scalar_lp_norm_laws (hM s) t%:E) hfS.
  have hgS0 := function_seminorm_nonnegative (finite_total_scalar_lp_norm_laws (hM s) p%:E) hgS.
  apply: lerD.
  - apply: le_trans (ler_wpM2r hfS0 hA) _; exact: (@ler_wpM2l R a ha _ _ hF).
  apply: le_trans (ler_wpM2r hgS0 hB) _; exact: (@ler_wpM2l R b hb _ _ hL).
pose rho (j : nat) := r-r/(j.+2%:R).
have hRho j : r/2 <= rho j /\ rho j < r.
  have hPos : 0 < (j.+2%:R : R) by rewrite ltr0n.
  have hStep : r/(j.+2%:R) <= r/2.
    apply: (@ler_wpM2l R r (ltW hr)).
    have hUnit : (j.+2%:R : R) \in [pred x in GRing.unit | 0 < x] by rewrite inE unitfE gt_eqF.
    have hTwo : (2 : R) \in [pred x in GRing.unit | 0 < x] by rewrite inE unitfE gt_eqF ?ltr0n.
    by rewrite (ler_pV2 hUnit hTwo) ler_nat.
  have hh : 0 < r/(j.+2%:R) by rewrite divr_gt0.
  have hHalfProd : r/2*2=r by rewrite -mulrA mulVf ?mulr1 // pnatr_eq0.
  have hSum : r/2+r/2=r by move: hHalfProd; rewrite mulr_natr mulr2n.
  have hDiff : r-r/2=r/2 by rewrite -{1}hSum addrK.
  split.
  - by rewrite /rho -{1}hDiff lerD2l lerN2.
  by rewrite /rho -[r in X in _ < X]addr0 ltrD2l oppr_lt0.
have hCover x : U x -> exists j, B (rho j) x.
  move=> hx; change (is_true (NX (x-c)<r)) in hx.
  pose d := r-NX (x-c).
  have hd : 0 < d by rewrite /d subr_gt0.
  pose j := Num.Def.archi_bound (r/d).
  exists j; change (is_true (NX (x-c)<rho j)).
  have hnatr : r/d < (j.+2%:R : R).
    apply: lt_le_trans (archi_boundP (divr_ge0 (ltW hr) (ltW hd))) _.
    by rewrite ler_nat; exact: leq_trans (leqnSn j) (leqnSn j.+1).
  have hdScale : r/(j.+2%:R) < d.
    rewrite ltr_pdivrMr ?ltr0n // mulrC -ltr_pdivrMr //.
  change (is_true (r/(j.+2%:R)<r-NX (x-c))) in hdScale.
  by rewrite /rho ltrBrDr addrC -ltrBrDr.
pose P (j : nat) := [set x : T | B (rho j) x -> `|f x| <= K].
have hAE j : measure_almost_everywhere Leb (P j).
  have [hs2 hs] := hRho j.
  have hv := @gt_7_26_weak_ball_local_mixed_value_bound R n c p (rho j) r t f w
    hn hp ht (lt_le_trans hHalf hs2) hs hf hw.
  apply: (@restricted_almost_everywhere_iff R T Leb (B (rho j)) _).1.
  apply: (@measure_almost_everywhere_mono R T (mu (rho j)) (hM (rho j)) _ _ _ hv)=> x hx.
  exact: le_trans hx (hAC _ hs2 hs).
have hAll := @measure_almost_everywhere_countable R T nat Leb hm setT P
  (countableP _) (fun j _ => hAE j).
have hLe : measure_almost_everywhere (mu r) [set x | `|f x| <= K].
  apply: (@restricted_almost_everywhere_iff R T Leb U _).2.
  apply: (@measure_almost_everywhere_mono R T Leb hm _ _ _ hAll)=> x hx hu.
  have [j hj] := hCover x hu.
  exact: hx j Logic.I hj.
split=> //.
have hEn : (total_scalar_lp_norm (mu r) +oo f <= K%:E)%E.
  apply: (@measure_essential_norm_of_almost_bound R T R (mu r) (hM r)
    (fun z : R => `|z|) (total_scalar_function f) K%:E); first by rewrite lee_fin.
  apply: (@measure_almost_everywhere_mono R T (mu r) (hM r) _ _ _ hLe)=> x hx.
  by exists (f x); split=> //; rewrite lee_fin.
have hfInf : total_scalar_lp (mu r) +oo f.
  split; first exact: leey.
  split; first exact: hf.2.1.
  split; last exact: hf.2.2.2.
  exact: le_lt_trans hEn (ltry K).
split=> //.
by move: hEn; rewrite -(@finite_total_scalar_lp_norm_exact R T (mu r) (hM r) +oo f hfInf) lee_fin.
Qed.
Corollary gt_7_26_weak_ball_mixed_lp_value :
  (0 < n)%N -> n%:R < p -> 1 < t -> t <= p -> 0 < r -> L r t f ->
  (forall j, L r p (w j) /\ @has_weak_derivative R n U hU 1%N
    (gt_one_coordinate_multiindex j) f (w j)) -> L r p f.
Proof.
move=> hn hp ht hTP hr hf hw.
have [_ [hInf _]] := gt_7_26_weak_ball_mixed_essential_value_bound hn hp ht hr hf hw.
have hFin := @measure_lp_infinity_exponent_interval R T R^o (fun z => `|z|) (@scalar_absolute_value_norm R)
  (mu r) (hM r) t p (total_scalar_function f) (ltW ht) hTP hf.2.1 hf.2.2.1 hInf.2.2.1.
split; first by rewrite lee_fin (le_trans (ltW ht) hTP).
by split; first exact hf.2.1; split; [exact hFin | exact hf.2.2.2].
Qed.
Corollary gt_7_26_weak_ball_mixed_lp_value_bound :
  (0 < n)%N -> n%:R < p -> 1 < t -> t <= p -> 0 < r -> L r t f ->
  (forall j, L r p (w j) /\ @has_weak_derivative R n U hU 1%N
    (gt_one_coordinate_multiindex j) f (w j)) ->
  L r p f /\ N r p f <= K*real_power (m r) p^-1.
Proof.
move=> hn hp ht hTP hr hf hw.
have hLp := gt_7_26_weak_ball_mixed_lp_value hn hp ht hTP hr hf hw.
split=> //.
have [hAE [hInf hSup]] := gt_7_26_weak_ball_mixed_essential_value_bound hn hp ht hr hf hw.
have hK0 : 0 <= K.
  apply: le_trans _ hSup.
  exact: (function_seminorm_nonnegative (finite_total_scalar_lp_norm_laws (hM r) +oo) hInf).
have hm0 : 0 <= m r by rewrite mulr_ge0 ?exprn_ge0 ?ltW //; exact: (euclidean_unit_ball_volumeE R n).2.
have hmE : mu r setT=(m r)%:E.
  have eU : U = [set x : T | `|x-c| < r].
    by apply/seteqP; split=> x /=; rewrite inner_norm_topologyE.
  by rewrite /measure_restrict setIT eU; exact: euclidean_ball_measure.
have hp1 : 1 <= p := le_trans (ltW ht) hTP.
pose kc := (fun _ : T => K).
have hKM := @measurable_total_constant R T (real_norm_metric_space (@scalar_absolute_value_norm R))
  (mu r) (hM r) K.
have [hK hKB] := @gt_7_1_finite_support_norm_bound R T (mu r) (hM r) p kc setT (m r) K
  hp1 hm0 hK0 (@measure_measurable_whole R T _ (hM r)) hmE hKM
  (fun _ _ => ltac:(by rewrite /kc ger0_norm)) (fun _ h => False_rect _ (h Logic.I)).
have ha := @LinfinitySequenceEnvelope.total_scalar_lp_absolute R T (mu r) (hM r) p%:E f hLp.
have hN : N r p f <= N r p (fun x => `|f x|).
  apply: (@finite_total_scalar_lp_norm_order R T (mu r) (hM r) p%:E _ _ hLp ha)=> x.
  by rewrite [leRHS]ger0_norm ?normr_ge0.
apply: le_trans hN (le_trans _ hKB).
exact: (@positive_finite_lp_norm_almost_order R T (mu r) (hM r) p _ kc ha hK
  (fun x => normr_ge0 _) (fun _ => hK0) hAE).
Qed.
End Ball.
