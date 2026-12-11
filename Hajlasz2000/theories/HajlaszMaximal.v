(** Hajłasz (2000), proof of Lemma 10, p. 236: the sets
    E_t = {x : (M|g|^p)^(1/p)(x) <= t} of an L_p function g on R^n
    are closed, and (M|g|^p)^(1/p) is finite L^n almost everywhere;
    the latter replaces the appeal to the maximal theorem of Stein
    (1970), Chapter I, §1.3, p. 5, by the Lebesgue points of |g|^p,
    Federer (1969), 2.9.9, pp. 156–157 (blueprint, Lemmas 4.2
    and 4.3). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal ereal topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric RealNormUP NormMetric HilbertFormCompactness
  EuclideanLebesgueDimensions EuclideanBallVolume InnerNormedTopology
  PartialFunctionUP
  PartialFunctionPostcomposition PartialNormPower MeasureUP MeasureAlmostUP
  MeasureAlmostBasic MeasureRestriction MeasureIntegralUP
  MeasureIntegralGraphEquivalence SummableRealFunctionUP RealPower
  RealPowerExponentOrder FunctionLatticeSeminormUP TotalScalarLpUP
  TotalScalarLpFiniteSeminorm TotalLoneSummability MeasureLpPowerIntegral.
From Hajlasz2000 Require Import HajlaszBallMeans HajlaszLebesguePoints.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [hajlasz_le_limit]: elementary passage to the limit
    d -> 0+ in an affine bound, used in the blueprint, proof of
    Lemma 4.2. *)
Lemma hajlasz_le_limit (R : realType) (a b c s : R) : 0 < s ->
  (forall d, 0 < d -> d <= s -> a <= b+c*d) -> a <= b.
Proof.
move=> hs h; apply/ler_addgt0Pr=> e he.
case: (leP c 0)=> hc.
  apply: le_trans (h s hs (lexx s)) _; rewrite lerD2l.
  exact: le_trans (mulr_le0_ge0 hc (ltW hs)) (ltW he).
pose d := Num.min s (e/c).
have hd : 0 < d by rewrite /d lt_min hs divr_gt0.
have hds : d <= s by rewrite /d ge_min lexx.
apply: le_trans (h d hd hds) _; rewrite lerD2l.
have hde : d <= e/c by rewrite /d ge_min lexx orbT.
by rewrite mulrC -ler_pdivlMr.
Qed.

(** Source for [hajlasz_power_affine_bound]: the elementary
    inequality (1+h)^k <= 1 + 2^k h for 0 <= h <= 1, used in the
    blueprint, proof of Lemma 4.2. *)
Lemma hajlasz_power_affine_bound (R : realType) (h : R) (k : nat) :
  0 <= h -> h <= 1 -> (1+h)^+k <= 1+2^+k*h.
Proof.
move=> h0 h1.
suff hs : (1+h)^+k <= 1+(2^+k-1)*h.
  by apply: le_trans hs _; nra.
elim: k=> [|k ih]; first by rewrite !expr0 subrr mul0r addr0.
have hq : (1:R) <= 2^+k by rewrite exprn_ege1 ?ler1n.
have hh : 0 <= h*(1-h) by rewrite mulr_ge0 // subr_ge0.
rewrite exprSr exprS.
apply: le_trans (ler_wpM2r (addr_ge0 ler01 h0) ih) _.
set q := (2:R)^+k.
have hqh : 0 <= (q-1)*(h*(1-h)) by rewrite mulr_ge0 // subr_ge0.
nra.
Qed.

Section MaximalClosed.
Variables (R : realType) (n : nat).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Variables (p : R) (W : X -> R).
Hypothesis hp : 1 < p.
Hypothesis hW : total_scalar_lp (measure_restrict Leb (setT : set T)) p%:E W.
Local Notation B c s := (hajlasz_ball c s).
Local Notation mu c s := (measure_restrict Leb (B c s)).
Local Notation hM c s := (measure_restrict_is_measure hLeb (B c s)).
Local Notation L c s f := (total_scalar_lp (mu c s) p%:E f).
Local Notation N c s f := (@hajlasz_ball_norm R n p c s f).
Local Notation Int c s f a :=
  (is_measure_integral (mu c s) (real_total_integrand f) a%:E).
Local Notation mass s := (@hajlasz_ball_mass R n s).
Local Notation Max t x := (@hajlasz_maximal_bound R n p W t x).
Local Notation c s := (real_power (mass s) p^-1).

(** Source for [hajlasz_lp_power_integral]: if f belongs to
    L_p(rho), then |f|^p is rho summable with integral equal to the
    p-th power of the L_p norm, Federer 2.4.12, p. 86. *)
Lemma hajlasz_lp_power_integral (Y : choiceType) (rho : set Y -> \bar R)
    (hrho : is_measure rho) (f : Y -> R) :
  total_scalar_lp rho p%:E f ->
  is_measure_integral rho (real_total_integrand (fun x => real_power `|f x| p))
    (real_power (finite_total_scalar_lp_norm rho p%:E f) p)%:E.
Proof.
move=> hf.
have hNorm := finite_total_scalar_lp_norm_exact hrho hf.
have hi := @measure_power_integral_from_finite_lp_norm R Y R^o
  (fun z : R^o => `|z|) (@scalar_absolute_value_norm R) rho hrho p
  (finite_total_scalar_lp_norm rho p%:E f) (total_scalar_function f)
  (ltW hp) hf.2.1 (esym hNorm).
apply: (measure_integral_graph_equivalent _ hi)=> x z.
rewrite real_total_integrand_graph.
split; first by move=> [y [hy <-]]; rewrite -(hy : f x = y).
by move=> <-; exists (f x).
Qed.

(** Source for [hajlasz_ball_norm_nonnegative]: nonnegativity of
    the L_p norm, Federer 2.4.12, p. 86. *)
Lemma hajlasz_ball_norm_nonnegative (x : T) s (f : X -> R) :
  L x s f -> 0 <= N x s f.
Proof.
move=> hf; rewrite /hajlasz_ball_norm.
exact: (function_seminorm_nonnegative
  (finite_total_scalar_lp_norm_laws (hM x s) p%:E) hf).
Qed.

(** Source for [hajlasz_ball_mass_root_grow]: the elementary
    estimate (alpha(n) (s+d)^n)^(1/p) <= (alpha(n) s^n)^(1/p)
    (1 + 2^n d/s) for 0 <= d <= s; blueprint, proof of Lemma 4.2. *)
Lemma hajlasz_ball_mass_root_grow s d : 0 < s -> 0 <= d -> d <= s ->
  c (s+d) <= c s*(1+2^+n*(d/s)).
Proof.
move=> hs hd hds.
have hq0 : 0 <= d/s by rewrite divr_ge0 // ltW.
have hq1 : d/s <= 1 by rewrite ler_pdivrMr // mul1r.
have e : mass (s+d) = mass s*(1+d/s)^+n.
  rewrite /hajlasz_ball_mass -mulrA; congr (_*_).
  rewrite -exprMn mulrDr mulr1 mulrCA mulfV ?mulr1 //.
  exact: lt0r_neq0.
have hm0 : 0 <= mass s := ltW (hajlasz_ball_mass_positive n hs).
have hge1 : 1 <= (1+d/s)^+n by rewrite exprn_ege1 // lerDl.
rewrite e real_power_product //; last exact: le_trans ler01 hge1.
rewrite ler_wpM2l ?real_power_nonnegative //.
have hp1 : p^-1 <= 1 by rewrite invf_le1 ?(lt_trans ltr01 hp) // ltW.
apply: le_trans (real_power_exponent_order_above_one hge1 hp1) _.
rewrite real_power_one_exponent; last exact: le_trans ler01 hge1.
exact: hajlasz_power_affine_bound.
Qed.

(** Source for [hajlasz_maximal_closed]: the set E_t is closed;
    Hajłasz (2000), proof of Lemma 10, p. 236 (“the sets E_t are
    closed”), and blueprint, Lemma 4.2. *)
Lemma hajlasz_maximal_closed t : closed [set x : T | Max t x].
Proof.
move=> x hx s hs /=.
have hc := real_power_nonnegative (mass s) p^-1.
pose k := t*c s*2^+n/s.
apply: (hajlasz_le_limit (c := k) hs)=> d hd hds.
have [z [hz hzx]] := hx _ (nbhsx_ballx x d hd).
have hxz : NX (x-z) < d := hzx.
have hsub : B x s `<=` B z (s+d).
  move=> y /= hy.
  have h := real_seminorm_triangle GX.1 (y-x) (x-z).
  rewrite addrA subrK in h.
  by apply: le_lt_trans h _; rewrite ltrD.
have hsd : 0 < s+d by rewrite addr_gt0.
have [hLz _] := hajlasz_ball_lp_restrict hp z (s+d) hW.
have [_ hN] := hajlasz_ball_lp_mono hp hsub hLz.
have ht : 0 <= t.
  have [hLs _] := hajlasz_ball_lp_restrict hp z s hW.
  have h := le_trans (hajlasz_ball_norm_nonnegative hLs) (hz s hs).
  by rewrite pmulr_lge0 ?real_power_strictly_positive
    ?hajlasz_ball_mass_positive in h.
apply: le_trans hN _; apply: le_trans (hz _ hsd) _.
apply: le_trans (ler_wpM2l ht (hajlasz_ball_mass_root_grow hs (ltW hd) hds)) _.
rewrite /k le_eqVlt; apply/orP; left; apply/eqP.
by field; exact: lt0r_neq0.
Qed.

(** Source for [hajlasz_maximal_finite_ae]: for L^n almost every x
    there is t with x in E_t, that is (M|g|^p)^(1/p)(x) < oo;
    Hajłasz (2000), proof of Lemma 10, p. 236, where it follows from
    the maximal theorem; here from the Lebesgue points of |g|^p,
    Federer 2.9.9, pp. 156–157, and the global L_p bound;
    blueprint, Lemma 4.3. *)
Lemma hajlasz_maximal_finite_ae :
  measure_almost_everywhere Leb [set x : T | exists t, Max t x].
Proof.
pose g x := real_power `|W x| p.
have hp0 : 0 < p := lt_trans ltr01 hp.
have hpi : 0 < p^-1 by rewrite invr_gt0.
pose Lam := finite_total_scalar_lp_norm (measure_restrict Leb (setT : set T))
  p%:E W.
have hLam : 0 <= Lam.
  exact: (function_seminorm_nonnegative (finite_total_scalar_lp_norm_laws
    (measure_restrict_is_measure hLeb (setT : set T)) p%:E) hW).
have hg1 : total_scalar_lp (measure_restrict Leb (setT : set T)) 1%:E g.
  have hi := hajlasz_lp_power_integral
    (measure_restrict_is_measure hLeb setT) hW.
  by apply: (summable_real_total_lone (measure_restrict_is_measure hLeb setT));
    exists (real_power Lam p).
apply: (measure_almost_everywhere_mono hLeb _
  (hajlasz_lp_lebesgue_points (lexx 1) hg1)).
move=> x /= hx.
have [d [hd hD]] := hajlasz_lebesgue_point_bound (lexx 1) hg1 hx ltr01.
have hcd : 0 < c d.
  by rewrite real_power_strictly_positive // hajlasz_ball_mass_positive.
have hg0 : 0 <= g x+1 by rewrite addr_ge0 ?real_power_nonnegative.
have ht1 : 0 <= real_power (g x+1) p^-1 := real_power_nonnegative _ _.
have ht2 : 0 <= Lam/c d by rewrite divr_ge0 // ltW.
exists (real_power (g x+1) p^-1+Lam/c d)=> s hs.
have [hLs hNs] := hajlasz_ball_lp_restrict hp x s hW.
have hN0 := hajlasz_ball_norm_nonnegative hLs.
have hms := hajlasz_ball_mass_positive n hs.
have hcs : 0 < c s by rewrite real_power_strictly_positive.
case: (ltP s d)=> hsd.
  have hI := hajlasz_lp_power_integral (hM x s) hLs.
  have h := hD s _ hs hsd hI.
  have hr0 : 0 <= (g x+1)*mass s := mulr_ge0 hg0 (ltW hms).
  have h' : N x s W <= real_power ((g x+1)*mass s) p^-1.
    by rewrite -real_power_le_root.
  rewrite real_power_product // in h'; last exact: ltW.
  by apply: le_trans h' _; rewrite ler_pM2r // lerDl.
have hmono : c d <= c s.
  have hmd := hajlasz_ball_mass_positive n hd.
  apply: real_power_monotone=> //; first exact: ltW hmd.
  rewrite /hajlasz_ball_mass ler_pM2l; last first.
    exact: (euclidean_unit_ball_volumeE R n).2.
  apply: lerXn2r=> //; rewrite nnegrE; exact: ltW.
apply: le_trans hNs _.
have e : Lam = Lam/c d*c d by rewrite mulfVK // lt0r_neq0.
rewrite [X in X <= _]e.
apply: le_trans (ler_wpM2l ht2 hmono) _.
by rewrite ler_pM2r // lerDr.
Qed.
End MaximalClosed.
