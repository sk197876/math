(** Giaquinta, Modica and Souček (1998), vol. II, Chap. 2, Sec. 4.3,
    Lemma 1, p. 232: for [L^1] almost all radii [r], every point of the
    sphere [Bdry U(a,r)] is a Lebesgue point of a Sobolev function [f]
    with [n - 1 < p], and the Lebesgue values are Hölder continuous on the
    sphere with exponent [1 - (n - 1)/p]. Blueprint lemmas [lem:shell],
    [lem:compare] and theorem [thm:main] of [blueprint/gms_blueprint.tex].
    The good radii are those where the energy [r |-> int_{B(a,r)} |Df|^p]
    is differentiable, by Federer (1969), 2.9.19, p. 164. The Hölder
    estimate compares the means of [f] on balls centred on the sphere, as
    in Morrey's Dirichlet growth theorem, Gilbarg and Trudinger (2001),
    Theorem 7.19, p. 165, whose hypothesis (7.48) is here available only
    for balls centred on the sphere; it replaces the Morrey inequality on
    spheres used by Giaquinta, Modica and Souček. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric InnerNormedTopology NormDifferentialUP
  RealMetricBackground
  EuclideanLebesgueDimensions EuclideanBallVolume LebesgueScalarMeasure
  RealPower RealPowerSuccessor MeasureUP MeasureBasic MeasureAlmostUP
  MeasureRestriction MetricClosedBalls PartialFunctionUP PartialFunctionBasic
  CenteredBallRelations MeasureApproximateLimitUP ApproximateLimitUniqueness
  EuclideanApproximateContext RealCurveDerivativeUP
  MonotoneStieltjesDifferentiation TotalScalarLpUP TotalScalarLpClosure
  TotalScalarLpFiniteSeminorm FunctionLatticeSeminormUP.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation
  MollificationLpRestriction PotentialMorreyMollification.
From Giaquinta1998 Require Import GmsLebesguePoint GmsBallNorms
  GmsApproximateLimit GmsLebesgueDecay GmsLebesgueNull.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [gms_inner_norm_triangle]: the triangle inequality of the
    Euclidean norm; auxiliary. *)
Lemma gms_inner_norm_triangle (R : realType) (n : nat)
    (x y : inner_metric_space (@euclidean_inner_productP R n)) :
  inner_norm (@euclidean_inner_productP R n) (x + y) <=
  inner_norm (@euclidean_inner_productP R n) x +
  inner_norm (@euclidean_inner_productP R n) y.
Proof. exact: (ler_normD x y). Qed.

Section Shell.
Variables (R : realType) (n : nat).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm hX).
Local Notation T := (inner_metric_space hX).
Local Notation MT := [the metricType R of T].
Variable mu : set X -> \bar R.
Hypotheses (hm : is_measure mu) (hfin : (mu setT < +oo)%E).
Hypothesis hcl : forall S : set MT, closed S -> measure_measurable mu S.

Let hfinA (A : set X) : mu A \is a fin_num.
Proof.
rewrite ge0_fin_numE ?(measure_nonnegative hm) //.
exact: le_lt_trans (measure_mono hm (@subsetT _ A)) hfin.
Qed.

(** Source for [gms_shell_density]: blueprint lemma [lem:shell]: the
    function [g(r) = mu(B(a,r))] is nondecreasing, hence differentiable at
    [L^1] almost all [r] by Federer (1969), 2.9.19, p. 164; at such [r]
    the shells [B(a,r+s) \ B(a,r-2s)], which contain the balls [U(x,s)]
    with [|x - a| = r], have measure at most [T0 s] for small [s]. *)
Lemma gms_shell_density (a : T) :
  exists Z : set R, @lebesgue_scalar_measure R Z = 0%E /\
    forall r : R, ~ Z r -> exists e T0 : R, 0 < e /\ 0 <= T0 /\
      forall x : T, NX (x - a) = r -> forall s : R, 0 < s -> s < e ->
        (mu [set z : T | (NX (z - x) < s)%R] <= (T0 * s)%:E)%E.
Proof.
pose C (r : R) := metric_closed_ball (a : MT) r.
pose g (r : R) := fine (mu (C r)).
have hCE r z : C r z <-> NX (z - a) <= r.
  by rewrite /C /metric_closed_ball /= inner_metric_distanceE -inner_normN
    opprB.
have hmono r r' : r <= r' -> g r <= g r'.
  move=> hrr.
  have hCC : (C r : set X) `<=` C r'.
    by move=> z /hCE hz; apply/hCE; exact: le_trans hz hrr.
  have hmo := measure_mono hm hCC.
  by rewrite /g fine_le ?hfinA.
have hae := monotone_real_derivative_exists_ae hmono.
exists (~` [set r | exists v : R, 0 <= v /\ has_real_curve_derivative g r v]).
split; first exact: hae.
move=> r hr.
have [v [hv hder]] : exists v : R, 0 <= v /\ has_real_curve_derivative g r v.
  by apply: contrapT=> h; apply: hr.
have [d [hd hdv]] := hder 1 ltr01.
exists (d / 2), (3 * (v + 1)); split; first by rewrite divr_gt0.
split; first by rewrite mulr_ge0 // addr_ge0.
move=> x hx s hs hsd.
have hs2 : 2 * s < d by move: hsd; rewrite ltr_pdivlMr // mulrC.
have h1 : g (r + s) - g r <= (v + 1) * s.
  have hh : 0 < `|s| < d by rewrite normr_gt0 gt_eqF //= ger0_norm ?ltW //; lra.
  have := hdv s hh; rewrite ltr_norml => /andP [_ hlt].
  have : (g (r + s) - g r) / s < v + 1 by lra.
  by rewrite ltr_pdivrMr // => /ltW.
have h2 : g r - g (r - 2 * s) <= (v + 1) * (2 * s).
  have hh : 0 < `|- (2 * s)| < d.
    by rewrite normrN normr_gt0 gt_eqF ?mulr_gt0 //= ger0_norm ?mulr_ge0 ?ltW.
  have := hdv (- (2 * s)) hh; rewrite ltr_norml => /andP [_ hlt].
  have e : (g (r + - (2 * s)) - g r) / - (2 * s) =
      (g r - g (r - 2 * s)) / (2 * s).
    have h2s : 2 * s != 0 by rewrite mulf_neq0 // gt_eqF.
    by rewrite invrN mulrN -mulNr opprB.
  rewrite e in hlt.
  have : (g r - g (r - 2 * s)) / (2 * s) < v + 1 by lra.
  by rewrite ltr_pdivrMr ?mulr_gt0 // => /ltW.
have hsub : [set z : T | NX (z - x) < s] `<=` C (r + s) `\` C (r - 2 * s).
  move=> z hz; have hzs : NX (z - x) < s := hz; split.
    apply/hCE; have := gms_inner_norm_triangle (z - x) (x - a).
    by rewrite addrA subrK hx => h; lra.
  move/hCE=> hz'.
  have := gms_inner_norm_triangle (x - z) (z - a).
  rewrite addrA subrK -[NX (x - z)]inner_normN opprB hx => h; lra.
have hsplit := hcl (@metric_closed_ball_closed R MT a (r - 2 * s))
  (C (r + s)).
have hCC : C (r + s) `&` C (r - 2 * s) = C (r - 2 * s).
  apply/seteqP; split=> z; first by case.
  move=> hz; split=> //; apply/hCE; have := (hCE _ z).1 hz; lra.
rewrite hCC in hsplit.
have hdiff : mu (C (r + s) `\` C (r - 2 * s)) =
    (g (r + s) - g (r - 2 * s))%:E.
  have hf2 := hfinA (C (r - 2 * s)).
  have hf3 := hfinA (C (r + s) `\` C (r - 2 * s)).
  rewrite /g hsplit fineD // [fine (mu (C (r - 2 * s))) + _]addrC addrK.
  by rewrite fineK.
apply: le_trans (measure_mono hm hsub) _; rewrite hdiff lee_fin.
have e3 : 3 * (v + 1) * s = (v + 1) * s + (v + 1) * (2 * s) by ring.
by rewrite e3; lra.
Qed.

End Shell.

Section Compare.
Variables (R : realType) (n : nat).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm hX).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Local Notation omega := (@euclidean_unit_ball_volume R n).
Local Notation B c a := [set z : T | NX (z - c) < a].
Local Notation L c a g :=
  (total_scalar_lp (measure_restrict Leb (B c a)) 1%:E g).
Local Notation N c a g :=
  (finite_total_scalar_lp_norm (measure_restrict Leb (B c a)) 1%:E g).

(** Source for [gms_campanato_compare]: blueprint lemma [lem:compare]:
    if [d = |x - x'| > 0] and the oscillations of [f] around [y] on
    [U(x,2d)] and around [y'] on [U(x',d)] are at most [C (2d)^alpha] and
    [C d^alpha] in mean, then [|y - y'| <= C (2^n 2^alpha + 1) d^alpha],
    because [U(x',d) c U(x,2d)]; compare Gilbarg and Trudinger (2001),
    Theorem 7.19, p. 165. *)
Lemma gms_campanato_compare (f : X -> R) (x x' : T) (y y' C alpha : R) :
  0 < NX (x - x') ->
  L x (2 * NX (x - x')) (fun z => `|f z - y|) ->
  N x (2 * NX (x - x')) (fun z => `|f z - y|) <=
    C * real_power (2 * NX (x - x')) alpha *
      (omega * (2 * NX (x - x')) ^+ n) ->
  L x' (NX (x - x')) f ->
  L x' (NX (x - x')) (fun z => `|f z - y'|) ->
  N x' (NX (x - x')) (fun z => `|f z - y'|) <=
    C * real_power (NX (x - x')) alpha * (omega * NX (x - x') ^+ n) ->
  `|y - y'| <=
    C * (2 ^+ n * real_power 2 alpha + 1) * real_power (NX (x - x')) alpha.
Proof.
set d := NX (x - x') => hd hLy hNy hLf hLy' hNy'.
have homega : 0 < omega by have [_ ?] := euclidean_unit_ball_volumeE R n.
have hmass : 0 < omega * d ^+ n by rewrite mulr_gt0 // exprn_gt0.
have hm := measure_restrict_is_measure hLeb (B x' d).
have hmE : measure_restrict Leb (B x' d) setT = (omega * d ^+ n)%:E.
  rewrite /measure_restrict setIT.
  have e : B x' d = [set z : T | `|z - x'| < d].
    by apply/seteqP; split=> z /=; rewrite inner_norm_topologyE.
  by rewrite e; exact: euclidean_ball_measure.
have hsub : B x' d `<=` B x (2 * d).
  move=> z hz; have hzd : NX (z - x') < d := hz.
  have := gms_inner_norm_triangle (z - x') (x' - x).
  rewrite addrA subrK -[NX (x' - x)]inner_normN opprB -/d => h /=; lra.
have hA := @measure_restrict_measurable R T Leb (B x (2 * d)) (B x' d)
  (@gt_ball_lebesgue_measurable R n x' d).
have [hLr hNr] := gt_7_2_restriction_lp_bound
  (measure_restrict_is_measure hLeb (B x (2 * d))) (lexx 1) hA hLy.
have e1 : measure_restrict (measure_restrict Leb (B x (2 * d))) (B x' d) =
    measure_restrict Leb (B x' d).
  apply: funext=> S; rewrite /measure_restrict; congr (Leb _).
  apply/seteqP; split=> z; first by case.
  by move=> [hz hS]; split; [exact: hsub|split].
rewrite e1 in hLr hNr.
have hgap := gms_lone_constant_gap hm (ltW hmass) hmE y y' hLf.
have e2 : omega * (2 * d) ^+ n = 2 ^+ n * (omega * d ^+ n).
  by rewrite exprMn mulrCA.
have e3 : real_power (2 * d) alpha = real_power 2 alpha * real_power d alpha.
  by rewrite real_power_product ?ler0n ?ltW.
have : `|y - y'| * (omega * d ^+ n) <=
    C * (2 ^+ n * real_power 2 alpha + 1) * real_power d alpha *
      (omega * d ^+ n).
  apply: le_trans hgap _; apply: le_trans (lerD (le_trans hNr hNy) hNy') _.
  by rewrite e2 e3 le_eqVlt; apply/orP; left; apply/eqP; ring.
by rewrite ler_pM2r.
Qed.

End Compare.

Section SphereHolder.
Variables (R : realType) (n : nat).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm hX).
Local Notation T := (inner_metric_space hX).
Local Notation MT := [the metricType R of T].
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation S := (real_line_metric R).
Variables (D : set X) (hD : forall x, D x -> norm_domain_interior NX D x).
Variables (p : R) (f : X -> R) (w : 'I_n -> X -> R).
Local Notation W x := ([ffun j => w j x] : X).
Local Notation Wlen := (fun x => NX (W x)).
Local Notation LD g := (total_scalar_lp (measure_restrict Leb D) p%:E g).
Hypotheses (hn : (0 < n)%N) (hp : 1 < p) (hpn : (n.-1)%:R < p).
Hypothesis hf : LD f.
Hypothesis hw : forall j, LD (w j) /\
  @has_weak_derivative R n D hD 1%N (gt_one_coordinate_multiindex j) f (w j).
Variables (a : T) (ra : R).
Hypothesis hball : forall z, NX (z - a) < ra -> D z.
Local Notation mu := (gms_energy_measure D p Wlen).
Local Notation alpha := (gms_holder_exponent n p).
Local Notation aplim f x y := (is_measure_approximate_limit
  (Leb : set MT -> \bar R) (@centered_closed_ball_relation R MT)
  (partial_function_total (f : X -> S)) x y).

(** Source for [gms_4_3_lemma_1]: Giaquinta, Modica and Souček (1998),
    vol. II, Chap. 2, Sec. 4.3, Lemma 1, p. 232, for real functions:
    for [L^1] almost all [r] in [(0, r_a)], every point [x] of the sphere
    [Bdry U(a,r)] is a Lebesgue point of [f] whose Lebesgue value is the
    approximate limit of [f] at [x] (part (i)), and the approximate limits
    are Hölder continuous on the sphere with exponent [1 - (n - 1)/p]
    (part (ii)). Blueprint theorem [thm:main]. *)
Theorem gms_4_3_lemma_1 :
  exists Z : set R, @lebesgue_scalar_measure R Z = 0%E /\
    forall r : R, 0 < r -> r < ra -> ~ Z r ->
      (forall x : T, NX (x - a) = r ->
        exists y : R, gms_lebesgue_value f x y /\ aplim f x y) /\
      exists K delta : R, 0 < delta /\
        forall (x x' : T) (y y' : R), NX (x - a) = r -> NX (x' - a) = r ->
          NX (x - x') < delta -> aplim f x y -> aplim f x' y' ->
          `|y - y'| <= K * real_power (NX (x - x')) alpha.
Proof.
have hmm := gms_energy_is_measure D p Wlen.
have hfin := gms_energy_sobolev_finite hp hw.
have hW0 x : 0 <= Wlen x := inner_norm_nonnegative _ _.
have [Z [hZ hshell]] := gms_shell_density hmm hfin
  (gms_energy_closed_measurable D p Wlen) a.
exists Z; split=> // r hr hra hZr.
have [e [T0 [he [hT0 hb]]]] := hshell r hZr.
have hr0 : 0 < ra - r by rewrite subr_gt0.
have hballx x : NX (x - a) = r -> forall z, NX (z - x) < ra - r -> D z.
  move=> hx z hz; apply: hball; have := gms_inner_norm_triangle (z - x) (x - a).
  by rewrite addrA subrK hx => h; apply: le_lt_trans h _; lra.
have hest x (hx : NX (x - a) = r) :=
  gms_energy_decay_estimate hn hp hpn hf hw hr0 (hballx x hx) he hT0 (hb x hx).
have hap x y : gms_lebesgue_value f x y -> aplim f x y.
  exact: (gms_lebesgue_value_approximate_limit (Y := S) hn).
have huniq x y y' : aplim f x y -> aplim f x y' -> y = y'.
  exact: (measure_approximate_limit_unique (euclidean_approximate_context R n)
    (@metric_hausdorff R [the metricType R of S])).
split.
  move=> x hx; have [y [hy _]] := hest x hx.
  by exists y; split=> //; exact: hap.
pose s0 := Num.min ((ra - r) / 2) (e / 2).
have hs0 : 0 < s0 by rewrite lt_min !divr_gt0.
pose C := gms_decay_constant n p T0.
exists (C * (2 ^+ n * real_power 2 alpha + 1)), (s0 / 2).
split; first by rewrite divr_gt0.
move=> x x' y y' hx hx' hxx' hy hy'.
have halpha : alpha != 0.
  have hp0 : 0 < p := lt_trans ltr01 hp.
  by rewrite gt_eqF // /gms_holder_exponent subr_gt0 ltr_pdivrMr // mul1r.
have [hd0|hd] := eqVneq (NX (x - x')) 0.
  have exx : x = x'.
    by apply/eqP; rewrite -subr_eq0; apply/eqP; move/eqP: hd0;
      rewrite inner_norm_eq0 => /eqP.
  rewrite -exx in hy'; rewrite (huniq x y y' hy hy') subrr normr0 hd0.
  by rewrite real_power_zero_base // mulr0.
have hdp : 0 < NX (x - x') by rewrite lt_def hd inner_norm_nonnegative.
have [z [hz hzs]] := hest x hx.
have [z' [hz' hzs']] := hest x' hx'.
rewrite (huniq x y z hy (hap x z hz)) (huniq x' y' z' hy' (hap x' z' hz')).
have h2d : 2 * NX (x - x') <= s0.
  by move: hxx'; rewrite ltr_pdivlMr // mulrC => /ltW.
have hd' : NX (x - x') <= s0 by lra.
have [_ [hL1 hN1]] := hzs (2 * NX (x - x')) (mulr_gt0 (ltr0n R 2) hdp) h2d.
have [hLf' [hL2 hN2]] := hzs' (NX (x - x')) hdp hd'.
exact: gms_campanato_compare hdp hL1 hN1 hLf' hL2 hN2.
Qed.

End SphereHolder.
