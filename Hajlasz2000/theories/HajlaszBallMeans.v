(** Hajłasz (2000), proof of Lemma 10, p. 236: means of a Sobolev
    function on balls. The Poincaré inequality on balls is
    Gilbarg and Trudinger (2001), (7.45), p. 164, with exponent p on
    both sides; two nested balls of comparable radii have comparable
    means when the normalised L_p norms of the gradient are bounded
    (blueprint, Lemmas 2.2 and 2.3). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal ereal topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric RealNormUP NormMetric NormDifferentialUP
  HilbertFormCompactness EuclideanLebesgueDimensions EuclideanBallVolume
  InnerNormedTopology
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralUniqueness
  MeasureIntegralGraphEquivalence SummableRealFunctionUP MeasurableTotalBasic
  FiniteMeasureBoundedNorm RealPower RealPowerExponentOrder
  FunctionLatticeSeminormUP TotalScalarLpUP TotalScalarLpClosure
  TotalScalarLpLattice TotalScalarLpFiniteSeminorm.
From GT2001 Require Import WeakDerivative SobolevCoordinateMultiindices
  SobolevTraceGradientApproximation PotentialMorreyMollification
  MollificationLpRestriction SobolevGradientLength PotentialLpHolder
  PotentialMeanPoincareWeakInterior.
From Giusti2003 Require Import BoundaryWeakDerivativeRestriction.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MaximalBound.
Variables (R : realType) (n : nat) (p : R).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm hX).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R n).

(** Source for [hajlasz_ball]: the open ball U(c,s) of the
    blueprint, section 1. *)
Definition hajlasz_ball (c : T) (s : R) : set T := [set x : T | NX (x-c) < s].

(** Source for [hajlasz_ball_norm]: the norm of the blueprint,
    section 1, the L_p norm of h on U(c,s) with respect to Lebesgue
    measure; Federer 2.4.12, p. 86, and 2.5.7, p. 98. *)
Definition hajlasz_ball_norm (c : T) (s : R) (h : X -> R) : R :=
  finite_total_scalar_lp_norm (measure_restrict Leb (hajlasz_ball c s)) p%:E h.

(** Source for [hajlasz_ball_mass]: alpha(n) s^n, the measure of
    an open ball of radius s, Federer 2.7.16, p. 135. *)
Definition hajlasz_ball_mass (s : R) : R :=
  euclidean_unit_ball_volume R n * s^+n.

(** Source for [hajlasz_maximal_bound]: the condition x in E_t(W) of
    the blueprint, section 1: (M W^p)(x)^(1/p) <= t, the maximal
    function of Hajłasz (2000), p. 236, applied to W^p. *)
Definition hajlasz_maximal_bound (W : X -> R) (t : R) (x : T) : Prop :=
  forall s : R, 0 < s ->
    hajlasz_ball_norm x s W <= t * real_power (hajlasz_ball_mass s) p^-1.
End MaximalBound.

Section BallMeans.
Variables (R : realType) (n : nat).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation T := (inner_metric_space hX).
Local Notation XT := (real_norm_metric_space GX).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Variable hU : forall x : XT, setT x -> norm_domain_interior NX setT x.
Variables (p : R) (u : X -> R) (w : 'I_n -> X -> R).
Hypotheses (hn : (0 < n)%N) (hp : 1 < p).
Hypothesis hu : total_scalar_lp (measure_restrict Leb (setT : set T)) p%:E u.
Hypothesis hw : forall i : 'I_n,
  total_scalar_lp (measure_restrict Leb (setT : set T)) p%:E (w i) /\
  has_weak_derivative hU (gt_one_coordinate_multiindex i) u (w i).
Local Notation B c s := (hajlasz_ball c s).
Local Notation mu c s := (measure_restrict Leb (B c s)).
Local Notation hM c s := (measure_restrict_is_measure hLeb (B c s)).
Local Notation L c s f := (total_scalar_lp (mu c s) p%:E f).
Local Notation N c s f := (@hajlasz_ball_norm R n p c s f).
Local Notation Int c s f a :=
  (is_measure_integral (mu c s) (real_total_integrand f) a%:E).
Local Notation mass s := (@hajlasz_ball_mass R n s).
Local Notation Wl := (fun x => NX ([ffun i => w i x] : X)).
Local Notation Max t x := (@hajlasz_maximal_bound R n p Wl t x).

(** Source for [hajlasz_restrict_whole]: restriction of Lebesgue
    measure to the whole space, Federer 2.1.2, p. 54. *)
Lemma hajlasz_restrict_whole : measure_restrict Leb (setT : set T) = Leb.
Proof. by apply: funext=> E; rewrite /measure_restrict setTI. Qed.

(** Source for [hajlasz_ball_lebesgue_measurable]: open balls are
    Lebesgue measurable, Federer 2.2.2, p. 61. *)
Lemma hajlasz_ball_lebesgue_measurable (c : T) s :
  measure_measurable Leb (B c s).
Proof. exact: gt_ball_lebesgue_measurable. Qed.

(** Source for [hajlasz_ball_mass_positive]: positivity of
    alpha(n) s^n, Federer 2.7.16, p. 135. *)
Lemma hajlasz_ball_mass_positive s : 0 < s -> 0 < mass s.
Proof.
move=> hs; rewrite /hajlasz_ball_mass mulr_gt0 ?exprn_gt0 //.
exact: (euclidean_unit_ball_volumeE R n).2.
Qed.

(** Source for [hajlasz_ball_measure]: the measure of U(c,s) is
    alpha(n) s^n, Federer 2.7.16, p. 135. *)
Lemma hajlasz_ball_measure (c : T) s : 0 < s -> (mu c s) setT = (mass s)%:E.
Proof.
move=> hs; rewrite /measure_restrict setIT.
have e : B c s = [set y : T | `|y-c| < s].
  by apply/seteqP; split=> z /=; rewrite inner_norm_topologyE.
by rewrite e; exact: euclidean_ball_measure.
Qed.

(** Source for [hajlasz_ball_lp_restrict]: the restriction of an
    L_p function from R^n to a ball, Federer 2.4.12, p. 86, and
    Gilbarg and Trudinger (2001), §7.5, p. 153. *)
Lemma hajlasz_ball_lp_restrict (c : T) s (f : X -> R) :
  total_scalar_lp (measure_restrict Leb (setT : set T)) p%:E f ->
  L c s f /\ N c s f <=
    finite_total_scalar_lp_norm (measure_restrict Leb (setT : set T)) p%:E f.
Proof.
rewrite hajlasz_restrict_whole=> hf.
exact: (@gt_7_2_restriction_lp_bound R T Leb hLeb p (ltW hp) (B c s)
  (hajlasz_ball_lebesgue_measurable c s) f hf).
Qed.

(** Source for [hajlasz_ball_lp_mono]: the L_p norm on a smaller
    ball is at most the L_p norm on a larger ball, Federer 2.4.12,
    p. 86. *)
Lemma hajlasz_ball_lp_mono (x : T) s (y : T) t (f : X -> R) :
  B y t `<=` B x s -> L x s f -> L y t f /\ N y t f <= N x s f.
Proof.
move=> hsub hf.
have hA := @measure_restrict_measurable R T Leb (B x s) (B y t)
  (hajlasz_ball_lebesgue_measurable y t).
have h := @gt_7_2_restriction_lp_bound R T (mu x s) (hM x s) p (ltW hp)
  (B y t) hA f hf.
have e : measure_restrict (mu x s) (B y t) = mu y t.
  apply: funext=> E; rewrite /measure_restrict setIA.
  congr (Leb (_ `&` _)); apply/seteqP; split=> z; first by case.
  by move=> hz; split=> //; exact: hsub.
by rewrite e in h.
Qed.

(** Source for [hajlasz_ball_sobolev]: the restriction of u and
    of its weak partial derivatives to U(c,r) belongs to
    W^{1,p}(U(c,r)), Gilbarg and Trudinger (2001), (7.16), p. 149,
    and §7.5, p. 153. *)
Lemma hajlasz_ball_sobolev (c : T) r :
  L c r u /\ forall i, L c r (w i) /\
    has_weak_derivative (@gt_ball_norm_domain_interior R n c r)
      (gt_one_coordinate_multiindex i) u (w i).
Proof.
split; first exact: (hajlasz_ball_lp_restrict c r hu).1.
move=> i; split; first exact: (hajlasz_ball_lp_restrict c r (hw i).1).1.
exact: (@giusti_10_3_weak_derivative_restrict R n (B c r) setT
  (@gt_ball_norm_domain_interior R n c r) hU (fun _ _ => Logic.I) 1%N _ u (w i)
  (hw i).2).
Qed.

(** Source for [hajlasz_ball_gradient_lp]: the length of the weak
    gradient belongs to L_p(U(c,s)), Gilbarg and Trudinger (2001),
    §7.5, p. 153. *)
Lemma hajlasz_ball_gradient_lp (c : T) s : L c s Wl.
Proof.
apply: (@gt_sobolev_gradient_length_lp R T n (mu c s) (hM c s) p (ltW hp)
  (fun x => [ffun i => w i x]))=> i.
have e : (fun x : T => [ffun j => w j x] i) = w i.
  by apply: funext=> x; rewrite ffunE.
by rewrite e; exact: ((hajlasz_ball_sobolev c s).2 i).1.
Qed.

(** Source for [hajlasz_ball_poincare]: Gilbarg and Trudinger
    (2001), (7.45), p. 164, on U(c,s), with d = 2s; blueprint,
    Lemma 2.2. The value a is the integral of u on U(c,s). *)
Lemma hajlasz_ball_poincare (c : T) s : 0 < s ->
  exists a : R, Int c s u a /\ L c s (fun x => u x-a/mass s) /\
    N c s (fun x => u x-a/mass s) <= 2^+n*s*N c s Wl.
Proof.
move=> hs.
have hsr : 0 < s < s+1 by rewrite hs /= ltrDl ltr01.
have [hu' hw'] := hajlasz_ball_sobolev c (s+1).
have [a [hA [hL hN]]] :=
  @gt_7_45_weak_interior_ball_mean_poincare R n c p s (s+1)
    u w hn hp hsr hu' hw' (hajlasz_ball_gradient_lp c s).
by exists a.
Qed.

(** Source for [hajlasz_ball_integral_unique]: uniqueness of the
    integral, Federer 2.4.2, p. 81. *)
Lemma hajlasz_ball_integral_unique (c : T) s (f : X -> R) a b :
  Int c s f a -> Int c s f b -> a = b.
Proof. by move=> ha hb; exact: EFin_inj (measure_integral_unique ha hb). Qed.

(** Source for [hajlasz_ball_constant_norm]: the L_p norm of a
    constant k on U(c,s) is |k| (alpha(n) s^n)^(1/p), Federer
    2.4.12, p. 86. *)
Lemma hajlasz_ball_constant_norm (c : T) s (k : R) : 0 < s ->
  L c s (fun _ => k) /\ N c s (fun _ => k) = `|k|*real_power (mass s) p^-1.
Proof.
move=> hs.
have hMass := hajlasz_ball_mass_positive hs.
have hMassE := hajlasz_ball_measure c hs.
have hMeas := @measurable_total_constant R T
  [the topologicalType of real_norm_metric_space (scalar_absolute_value_norm R)]
  (mu c s) (hM c s) k.
have hInt := @finite_measure_constant_integral R T (mu c s) (hM c s) (mass s)
  (real_power `|k| p) hMassE.
have hConst : Int c s (fun _ => real_power `|k| p) (real_power `|k| p*mass s).
  apply: (measure_integral_graph_equivalent _ hInt)=> x z.
  by rewrite real_total_integrand_graph.
have [hL hEq] := @gt_scalar_lp_of_power R T (mu c s) (hM c s) p (fun _ => k)
  (real_power `|k| p*mass s) (ltW hp)
  (mulr_ge0 (real_power_nonnegative _ _) (ltW hMass)) hMeas hConst.
split; first exact hL.
rewrite /hajlasz_ball_norm hEq real_power_product
  ?real_power_nonnegative ?ltW //.
by rewrite real_power_root_cancel ?normr_ge0 //; exact: lt_trans ltr01 hp.
Qed.

(** Source for [hajlasz_ball_mass_root_compare]: if s' <= s <= 2s',
    then (alpha(n) s^n)^(1/p) <= 2^n (alpha(n) s'^n)^(1/p); blueprint,
    proof of Lemma 2.3. *)
Lemma hajlasz_ball_mass_root_compare s s' :
  0 < s' -> s' <= s -> s <= 2*s' ->
  real_power (mass s) p^-1 <= 2^+n*real_power (mass s') p^-1.
Proof.
move=> hs' hss' hs2.
have hs : 0 < s := lt_le_trans hs' hss'.
have hq : 1 <= s/s' by rewrite ler_pdivlMr // mul1r.
have hq2 : s/s' <= 2 by rewrite ler_pdivrMr.
have e : mass s = mass s'*(s/s')^+n.
  rewrite /hajlasz_ball_mass exprMn exprVn -mulrA; congr (_*_).
  by rewrite mulrCA mulfV ?mulr1 // expf_neq0 // lt0r_neq0.
have hq0 : 0 <= s/s' := le_trans ler01 hq.
rewrite e real_power_product;
  [|exact: ltW (hajlasz_ball_mass_positive hs')|exact: exprn_ge0].
rewrite mulrC ler_wpM2r ?real_power_nonnegative //.
have hq1 : 1 <= (s/s')^+n by rewrite exprn_ege1.
have hp1 : p^-1 <= 1 by rewrite invf_le1 ?(lt_trans ltr01 hp) // ltW.
apply: le_trans (real_power_exponent_order_above_one hq1 hp1) _.
rewrite real_power_one_exponent; last exact: exprn_ge0.
by rewrite lerXn2r ?nnegrE ?ler0n.
Qed.

(** Source for [hajlasz_ball_mean_compare]: blueprint, Lemma 2.3.
    If U(y,s') is contained in U(x,s), s' <= s <= 2s', and the
    normalised L_p norms of the gradient on balls centred at x and y
    are at most t, then the means of u on the two balls differ by at
    most 2^(2n+1) t s. *)
Lemma hajlasz_ball_mean_compare (x y : T) s s' t a b :
  0 < s' -> s' <= s -> s <= 2*s' -> B y s' `<=` B x s ->
  Max t x -> Max t y -> Int x s u a -> Int y s' u b ->
  `|a/mass s-b/mass s'| <= 2^+(2*n+1)*t*s.
Proof.
move=> hs' hss' hs2 hsub hMx hMy ha hb.
have hs : 0 < s := lt_le_trans hs' hss'.
have [a' [ha' [hLa hNa]]] := hajlasz_ball_poincare x hs.
have [b' [hb' [hLb hNb]]] := hajlasz_ball_poincare y hs'.
rewrite -(hajlasz_ball_integral_unique ha' ha).
rewrite -(hajlasz_ball_integral_unique hb' hb).
have [hLa' hNa'] := hajlasz_ball_lp_mono hsub hLa.
pose k := a'/mass s-b'/mass s'.
have hLaws := @finite_total_scalar_lp_norm_laws R T (mu y s') (hM y s') p%:E.
have hNeg := total_scalar_lp_scale (hM y s') (-1) hLa'.
have eK : (fun _ : X => k) =
    (fun x => (u x-b'/mass s')+(-1)*(u x-a'/mass s)).
  by apply: funext=> z; rewrite /k; ring.
have hTri := function_seminorm_triangle hLaws hLb hNeg.
rewrite -eK (function_seminorm_scale hLaws (-1) hLa') normrN1 mul1r in hTri.
have [_ hK] := hajlasz_ball_constant_norm y k hs'.
rewrite /hajlasz_ball_norm in hK; rewrite hK in hTri.
have hMs' := hajlasz_ball_mass_positive hs'.
have hRoot' : 0 < real_power (mass s') p^-1 :=
  real_power_strictly_positive _ hMs'.
have hCmp := hajlasz_ball_mass_root_compare hs' hss' hs2.
have hWx := hMx s hs.
have hWy := hMy s' hs'.
have ht : 0 <= t.
  have h0 : 0 <= N y s' Wl.
    exact: (function_seminorm_nonnegative hLaws
      (hajlasz_ball_gradient_lp y s')).
  have h1 := le_trans h0 hWy.
  by rewrite pmulr_lge0 in h1.
have h2n : (0:R) <= 2^+n by rewrite exprn_ge0.
have hBound : `|k|*real_power (mass s') p^-1 <=
    (2^+n*t*(s'+2^+n*s))*real_power (mass s') p^-1.
  apply: le_trans hTri _.
  have e1 : N y s' (fun x => u x-b'/mass s') <=
      2^+n*s'*(t*real_power (mass s') p^-1).
    apply: le_trans hNb _; apply: ler_wpM2l hWy.
    exact: mulr_ge0 h2n (ltW hs').
  have e2 : N y s' (fun x => u x-a'/mass s) <=
      2^+n*s*(t*(2^+n*real_power (mass s') p^-1)).
    apply: le_trans hNa' _; apply: le_trans hNa _.
    have h2s : 0 < 2^+n*s by rewrite mulr_gt0 // exprn_gt0.
    rewrite ler_pM2l //.
    by apply: le_trans hWx _; exact (ler_wpM2l ht hCmp).
  apply: le_trans (lerD e1 e2) _.
  by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
rewrite ler_pM2r // in hBound.
apply: le_trans hBound _.
have e : (2:R)^+(2*n+1) = 2^+n*(2^+n*2).
  by rewrite mul2n -addnn !exprD expr1 mulrA.
rewrite e.
set q := (2:R)^+n.
have hq1 : 1 <= q by rewrite /q exprn_ege1 ?ler1n.
have hat : 0 <= q*t by rewrite mulr_ge0 // (le_trans ler01 hq1).
have has : s' <= q*s.
  by apply: le_trans hss' _; rewrite ler_peMl // ltW.
nra.
Qed.
End BallMeans.
