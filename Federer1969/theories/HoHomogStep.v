(** MK2.tex, Theorem 6.29 [thm:ho] (homog), ll. 2844–2851, and its
    proof, ll. 3052–3105, with Federer (1969), 5.2.15, pp. 554–558:
    the step of order q + 3 >= 3 of the homogeneous estimate.

    - [ho_homog_step_constant], [ho_homog_step_arith]: the final count
      of the step for Omega_(i) = 0; the bound is linear in the bound F
      of the sum of order q + 2.
    - [ho_homog_entry_bound]: the order-(q+1) bound N^2 B_(q+1) of the
      entries of A of HoHomogChain.v, with S_max = L (1 + m F_0).
    - [ho_homog_step_term]: assuming 5.2.14, if G does not depend on
      its first two variables, alpha_p <= L for 2 <= p <= q + 4 and the
      sum of order q + 2 on B(b, rho_(q+2)) is at most F <= F_0, then
      the summand of order q + 3 on B(b, rho_(q+3)) is at most
      C(q, L, F_0) F.

    Proof of [ho_homog_step_term]. The radii and the bounds of the
    partials D_w f, 1 <= size w <= q + 2, on K = U(b, rho_(q+2)) are
    those of the proof of (est) (MK2 ll. 2961–2990). Since G does not
    depend on its first two variables, Omega_(i) = 0 on U(b, rho)
    ([ho_homogeneous_omega_first]), so B_1 = 0. The entries of A depend
    on D f only; their order-(q+1) bound is [ho_homog_entry_order_bound]
    with H_2 = m F_0 / rho^delta, the Hölder bound of D f on K. The
    coefficients have the Hölder bound alpha_3 h_delta(Df|B(b, rho))
    ([ho_homog_coefficient]). The step estimate
    [ho_step_omega_estimate], [ho_step_jet_estimate] and
    [ho_homog_step_arith] conclude. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal ereal topology lra ring.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanHomInnerCharts InnerProductUP
  InnerProductLaws InnerNorm InnerMetric InnerConvex HilbertFormCompactness
  ProductInner ScalarInnerProduct RealNormUP NormMetric NormDifferentialUP
  NormClassOneUP NormRegularity CurrentMapDifferential SymmetricForms
  SymmetricOperatorNorm ContinuousMultilinearUP ContinuousMultilinearSealed
  CoveringFamilyUP MetricClosedBalls RealPower RealPowerSuccessor
  RealPowerDivision RealPowerExponentOrder HolderConstant
  EllipticSystemForms FrozenSystemStatements DifferenceQuotientBasics
  RegularityStatement RegularityJetPartials RegularityOmega
  RegularityQ2Bounds HoStatement HoLegendre HoScaledNormLaws HoQualitative
  HoQ2Setup HoOrderBound HoOmegaBound HoIngredientBounds HoStepEstimate
  HoTheoremArith HoTheoremSkeleton HoTheoremBase HoStepProofData
  HoStepProofArith HoHomogChain HoHomogBall EuclideanRankOneInner.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [ho_homog_ge0]: nonnegativity of sums, products,
    quotients and powers of nonnegative reals (Federer 1.1, p. 8). *)
Local Ltac ho_homog_ge0 := repeat first
  [ assumption | exact: ler0n | exact: ler01
  | exact: real_power_nonnegative | apply: exprn_ge0 | apply: mulrn_wge0
  | apply: divr_ge0 | apply: mulr_ge0 | apply: addr_ge0
  | rewrite invr_ge0 ].

Section HoHomogStepArith.
Variables (R : realType) (m k : nat).
Local Notation a := ((m * k)%:R : R).
Local Notation M := (m%:R : R).

(** Source for [ho_homog_step_constant]: MK2 thm:ho (homog), proof,
    ll. 3070–3105, with ll. 3040–3051: the constant of the homogeneous
    step of order q + 3, built from m, k, q, the constant Gamma of
    [ho_step_omega_estimate] and the bound B_A of the entries of A. *)
Definition ho_homog_step_constant (q : nat) (Gam BA : R) : R :=
  (m ^ q.+3)%:R * ((m ^ q.+3)%:R * (Gam * (1 + 3 * 2 ^+ q.+2) *
    (M * (3 * 2 ^+ q.+2) + 2 * ((2 + a) ^+ (2 * q.+1) * 2 ^+ q.+2 * BA) +
      3 * (a * a) * M * BA))).

(** Source for [ho_homog_step_constant_ge0]: the constant is
    nonnegative. *)
Lemma ho_homog_step_constant_ge0 (q : nat) (Gam BA : R) :
  0 <= Gam -> 0 <= BA -> 0 <= ho_homog_step_constant q Gam BA.
Proof. by move=> hG hBA; rewrite /ho_homog_step_constant; ho_homog_ge0. Qed.

(** Source for [ho_homog_step_arith]: MK2 thm:ho (homog), proof,
    ll. 3070–3105, with ll. 3040–3051: the final count of the step of
    order q + 3 for B_1 = 0, t = rho, B_f = rho F and the weight
    tau = r' - r with tau <= rho <= 3 2^(q+2) tau. *)
Lemma ho_homog_step_arith (q : nat) (Gam rho F tau delta BA : R) :
  0 <= Gam -> 0 < rho -> 0 <= F -> 0 <= BA -> 0 < delta -> delta <= 1 ->
  0 < tau -> tau <= rho -> rho <= 3 * 2 ^+ q.+2 * tau ->
  rho ^+ q.+2 * ((m ^ q.+3)%:R * \sum_(t : {ffun 'I_q.+3 -> 'I_m})
    (Gam * ho_step_partial_bound m k tau (BA / rho)
      (ho_omega_bound m k rho 0 BA (rho * F) q.+2 q.+1 / rho)
      (rho * F / rho ^+ q.+1 / rho) +
     real_power rho delta * (Gam * ho_step_partial_bound m k tau (BA / rho)
      (ho_omega_bound m k rho 0 BA (rho * F) q.+2 q.+1 / rho)
      (rho * F / rho ^+ q.+1 / rho) / real_power tau delta))) <=
  ho_homog_step_constant q Gam BA * F.
Proof.
move=> hG hr hF hBA0 hd hd1 ht htr hrt.
have hM : 0 <= M := ler0n _ _.
have ha0 : 0 <= a := ler0n _ _.
have hr0 : 0 <= rho := ltW hr.
have hrF0 : 0 <= rho * F := mulr_ge0 hr0 hF.
have hr0' : rho != 0 := lt0r_neq0 hr.
have ht0 : tau != 0 := lt0r_neq0 ht.
have hrq : rho ^+ q != 0 := expf_neq0 _ hr0'.
have hNI : #|{: 'I_m * 'I_k}|%:R = a :> R by rewrite card_prod !card_ord.
set Om := ho_omega_bound m k rho 0 BA (rho * F) q.+2 q.+1.
have hOm0 : 0 <= Om by apply: ho_omega_bound_ge0.
have hOm : Om <= (2 + a) ^+ (2 * q.+1) *
    (2 ^+ q.+2 * (0 + rho * F * BA / rho ^+ 2) / rho ^+ q).
  by have := ho_omega_bound_closed m k hr q.+2 q (lexx 0) hBA0 hrF0;
    rewrite hNI.
set PB := ho_step_partial_bound m k tau (BA / rho) (Om / rho)
  (rho * F / rho ^+ q.+1 / rho).
have hPB : rho ^+ q.+2 * PB <=
    M * F * (rho / tau) + 2 * ((2 + a) ^+ (2 * q.+1) * 2 ^+ q.+2 *
      (F * BA)) + 3 * (a * a) * M * (F * BA).
  rewrite /PB /ho_step_partial_bound hNI mulrDr mulrDr.
  have e1 : rho ^+ q.+2 * (tau^-1 * ((rho * F / rho ^+ q.+1 / rho) *+ m)) =
      M * F * (rho / tau).
    by rewrite -mulr_natr !exprS; field; rewrite hr0' ht0 hrq.
  have e3 : rho ^+ q.+2 * (3 * (a * (a * (BA / rho))) *
      ((rho * F / rho ^+ q.+1 / rho) *+ m)) = 3 * (a * a) * M * (F * BA).
    by rewrite -mulr_natr !exprS; field; rewrite hr0' hrq.
  rewrite e1 e3 lerD2r lerD2l mulrCA ler_wpM2l //.
  have hp0 : 0 <= rho ^+ q.+2 / rho by rewrite divr_ge0 ?exprn_ge0.
  apply: le_trans (_ : _ <= rho ^+ q.+2 / rho * Om) _.
    by rewrite le_eqVlt; apply/orP; left; apply/eqP; field.
  apply: le_trans (ler_wpM2l hp0 hOm) _.
  rewrite le_eqVlt; apply/orP; left; apply/eqP.
  by rewrite !exprS expr0; field; rewrite hr0' hrq.
have hrtk : rho / tau <= 3 * 2 ^+ q.+2 by rewrite ler_pdivrMr.
set c3 := M * (3 * 2 ^+ q.+2) +
  2 * ((2 + a) ^+ (2 * q.+1) * 2 ^+ q.+2 * BA) + 3 * (a * a) * M * BA.
have hPB3 : rho ^+ q.+2 * PB <= c3 * F.
  apply: le_trans hPB _.
  have -> : c3 * F = M * F * (3 * 2 ^+ q.+2) +
      2 * ((2 + a) ^+ (2 * q.+1) * 2 ^+ q.+2 * (F * BA)) +
      3 * (a * a) * M * (F * BA) by rewrite /c3; ring.
  rewrite lerD2r lerD2r.
  by apply: ler_wpM2l; [exact: mulr_ge0|exact: hrtk].
have hPB0 : 0 <= PB.
  rewrite /PB /ho_step_partial_bound.
  by ho_homog_ge0; exact: ltW.
set Bst := Gam * PB.
have hratio : real_power rho delta / real_power tau delta <= 3 * 2 ^+ q.+2.
  rewrite -real_power_division //.
  have h1 : 1 <= rho / tau by rewrite ler_pdivlMr // mul1r.
  apply: le_trans hrtk.
  have := real_power_exponent_order_above_one h1 hd1.
  by rewrite real_power_one_exponent // divr_ge0 ?ltW.
have hrat0 : 0 <= real_power rho delta / real_power tau delta.
  by rewrite divr_ge0 ?real_power_nonnegative.
have e : Bst + real_power rho delta * (Bst / real_power tau delta) =
    Bst * (1 + real_power rho delta / real_power tau delta) by ring.
set mq := (m ^ q.+3)%:R : R.
have hmq : 0 <= mq := ler0n _ _.
rewrite ho_sum_ffun_const e -/mq.
have -> : ho_homog_step_constant q Gam BA =
    mq * (mq * (Gam * (1 + 3 * 2 ^+ q.+2) * c3)) by [].
have e2 : rho ^+ q.+2 * (mq * (mq * (Bst * (1 + real_power rho delta /
    real_power tau delta)))) = mq * (mq * (Gam *
    ((1 + real_power rho delta / real_power tau delta) * (rho ^+ q.+2 * PB)))).
  by rewrite /Bst; ring.
rewrite e2; apply: le_trans (_ : _ <= mq * (mq * (Gam *
  ((1 + 3 * 2 ^+ q.+2) * (c3 * F))))) _.
  apply: ler_wpM2l=> //; apply: ler_wpM2l=> //; apply: ler_wpM2l=> //.
  apply: ler_pM=> //; first by rewrite addr_ge0.
  - by rewrite mulr_ge0 ?exprn_ge0.
  - by rewrite lerD2l.
by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.
End HoHomogStepArith.

Section HoHomogStep.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation hS := (scalar_inner_productP R).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation T := (inner_metric_space hX).
Local Notation TH := (inner_metric_space hH).
Local Notation hXY := (product_inner_productP hX hY).
Local Notation hP := (product_inner_productP hXY hH).
Local Notation P := ((X * Y) * H)%type.
Local Notation NP := (inner_norm hP).
Local Notation GP := (inner_norm_real_norm hP).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation NS := (fun t : R^o => `|t|).
Local Notation ZNG :=
  (fun j => @ContinuousMultilinear.norm R j P R^o NP NS GP GS).
Local Notation D := (@current_map_differential R m k).
Local Notation B := (@metric_closed_ball R T).
Local Notation Bo := (@metric_open_ball R T).
Local Notation e := (@coordinate_basis R m).
Local Notation ey := (@coordinate_basis R k).
Local Notation Dy := (regularity_partial hY).
Local Notation sum := (@ho_derivative_sum R m k).
Local Notation IP := ((('I_m + 'I_k) + ('I_m * 'I_k))%type).
Local Notation I := ('I_m * 'I_k)%type.
Local Notation Er := (fun q : I => euclidean_rank_one_hom (e q.1) (ey q.2)).

(** Source for [ho_homog_entry_bound]: MK2 thm:ho (homog), proof,
    l. 3070, cf. eq:ho:AO, l. 3020: the order-(q+1) bound N^2 B_(q+1)
    of the entries of A of [ho_homog_entry_order_bound], with the
    bound F_0 of the partials and S_max = L (1 + m F_0). *)
Definition ho_homog_entry_bound (q : nat) (L F0 : R) : R :=
  #|{: IP}|%:R * (#|{: IP}|%:R *
    ho_homog_value_bound m k F0 (L * (1 + m%:R * F0)) q.+1).

(** Source for [ho_homog_entry_bound_ge0]: the bound is nonnegative. *)
Lemma ho_homog_entry_bound_ge0 (q : nat) (L F0 : R) :
  0 <= L -> 0 <= F0 -> 0 <= ho_homog_entry_bound q L F0.
Proof.
move=> hL hF; rewrite /ho_homog_entry_bound /ho_homog_value_bound.
by ho_homog_ge0.
Qed.

(** Source for [ho_homog_step_term]: MK2 thm:ho (homog), ll. 2844–2851,
    and its proof, ll. 3052–3105, with the proof of (est),
    ll. 2961–3051, and Federer 5.2.15, pp. 554–558, for the order
    q + 3; eps = min(eps_0, c/4) (MK2 lem:H, l. 2362). *)
Theorem ho_homog_step_term (c M delta eps0 Gamma0 : R) :
  federer_5_2_14_holds R m k ->
  @federer_5_2_14_conclusion R m k c M delta eps0 Gamma0 ->
  0 < c -> c < M -> 0 < delta -> delta < 1 ->
  exists Gam : R, 0 <= Gam /\
  forall (q : nat) (V : set P) (G : P -> R^o) (U : set X) (f : X -> Y)
      (A : X -> S_m H R^o 2) (b : T) (rho : R) (Z : set P)
      (alpha : nat -> R) (E F F0 L : R),
    ho_hypotheses c M q.+3 V G U f delta A b rho Z alpha ->
    (forall z w : P, V z -> V w -> z.2 = w.2 -> G z = G w) ->
    ho_E U f b rho delta = E%:E ->
    alpha 3%N * E <= Num.min eps0 (c / 4) ->
    0 <= F -> F <= F0 -> 0 <= L ->
    (forall p : nat, (2 <= p <= q.+4)%N -> alpha p <= L) ->
    (sum f b rho (ho_radius rho q.+2) delta q.+2 <= F%:E)%E ->
    (ho_derivative_term f b rho (ho_radius rho q.+3) delta q.+3 <=
      (ho_homog_step_constant m k q Gam (ho_homog_entry_bound q L F0) * F)%:E
    )%E.
Proof.
move=> h5214 hcon hc hcM hd0 hd1.
have [Gam [hGam hEst]] :=
  ho_step_omega_estimate hcon hc (ltW hcM) hd0 (ltW hd1).
exists Gam; split; first exact: ltW.
move=> q V G U f A b rho Z alpha E F F0 L hyp hcyl hE hsm hF0 hFF0 hL hal
  hsum.
have [hq [hVo [hG [hUo [hf [hfin [hUV [hEL [hA [hrho [hBU [hZV [hZc
  [hpsiZ [halJ hUps]]]]]]]]]]]]]]] := hyp.
(* the ball U' = U(b, rho) *)
set U' := Bo b rho.
have hInt y : U' y -> norm_domain_interior NX U' y.
  exact: ho_open_ball_interior.
have hBoB : U' `<=` B b rho by move=> x hx; exact: ltW.
have hU'U : U' `<=` U by move=> x hx; exact: hBU (hBoB x hx).
have hfQ : norm_class GX GY U' f q.+3 :=
  (ho_conclusions_of_5_2_14 h5214 hc hd0 hd1 hyp).1.1.
have hf1 : norm_class GX GY U' f 1 := norm_class_lower (isT : 1 <= q.+3)%N hfQ.
have hfq : norm_class GX GY U' f q.+2 :=
  norm_class_lower (leqnSn q.+2) hfQ.
have hyp' := ho_hypotheses_federer hc hd0 hd1 hyp.
have hDf x : U' x -> D U' f x = D U f x.
  by move=> hx; exact: current_map_differential_open_subset hf hU'U
    (hInt x hx).
have hlift x : U' x -> regularity_lift U' f x = regularity_lift U f x.
  by move=> hx; rewrite /regularity_lift hDf.
(* radii *)
set rho1 := ho_radius rho q.+2.
set r := ho_radius rho q.+3.
set d := rho / 2 ^+ q.+3.
have hd : 0 < d by rewrite divr_gt0 ?exprn_gt0.
have h2q : (2 : R) ^+ q.+2 != 0 by rewrite expf_neq0.
have hrho1 : rho1 = r + d.
  by rewrite /rho1 /r /ho_radius /d [2 ^+ q.+3]exprS; field.
have hr0 : 0 < r := ho_radius_gt0 q.+3 hrho.
have hrho10 : 0 < rho1 := ho_radius_gt0 q.+2 hrho.
have hrho1rho : rho1 < rho.
  exact: lt_le_trans (ho_radius_lt q.+1 hrho)
    (@ho_radius_le R rho q.+1 hrho isT).
set r2 := r + d / 3.
set r' := r + 2 * d / 3.
have hrr2 : r < r2 by rewrite /r2; lra.
have hr2r' : r2 < r' by rewrite /r2 /r'; lra.
have hr'rho1 : r' < rho1 by rewrite hrho1 /r'; lra.
have htau0 : 0 < r' - r by rewrite /r'; lra.
have htr : r' - r <= rho by rewrite /r'; lra.
have hrt : rho <= 3 * 2 ^+ q.+2 * (r' - r).
  rewrite le_eqVlt; apply/orP; left; apply/eqP.
  by rewrite /r' /d [2 ^+ q.+3]exprS; field.
have hr'rho : r' < rho := lt_trans hr'rho1 hrho1rho.
set K := Bo b rho1.
have hKU' : K `<=` U' by move=> x hx; exact: lt_trans hx hrho1rho.
have hKB : K `<=` B b rho1 by move=> x hx; exact: ltW.
(* the partials of f on K *)
have hsize (w : seq 'I_m) : (1 <= size w <= q.+2)%N ->
    ho_size_bound hY K rho delta (Dy U' f w) (F / rho ^+ (size w).-1).
  move=> hw; have [hw1 hw2] := andP hw.
  apply: (ho_step_partial_size hrho (ltW hrho10) hrho1rho hKB).
    by apply: norm_class_lower hfQ; exact: leq_trans hw2 (leqnSn _).
  apply: le_trans hsum.
  have hts := ho_derivative_term_le_sum f b delta (ltW hrho) (ltW hrho10) hw.
  exact: hts.
have hcol (i : 'I_m) x : K x -> Dy U' f [:: i] x = D U' f x (e i).
  by move=> hx; apply: ho_partial_ball_column=> //; exact: hKU'.
have hsz1 (i : 'I_m) : ho_size_bound hY K rho delta (Dy U' f [:: i]) F.
  by have := hsize [:: i] isT; rewrite /= expr0 divr1.
have [_ hDfH] := ho_step_differential_bounds hrho hF0 hcol hsz1.
(* the Hölder bound H_2 of D f on K *)
have hP0 : 0 < real_power rho delta := real_power_strictly_positive delta hrho.
have hF00 : 0 <= F0 := le_trans hF0 hFF0.
set H2 := m%:R * F0 / real_power rho delta.
have hH2 : is_holder_bound (K : set T)
    ((fun x => (regularity_lift U' f x).2) : T -> TH) delta H2.
  case: hDfH=> _ hh; split.
    by rewrite /H2 divr_ge0 ?mulr_ge0 ?ler0n // ltW.
  move=> x y hx hy; apply: le_trans (hh x y hx hy) _.
  apply: ler_wpM2r; first exact: real_power_nonnegative.
  rewrite /H2 ler_pM2r ?invr_gt0 //.
  by apply: ler_wpM2l; [exact: ler0n|exact: hFF0].
(* the order bounds of the entries of A *)
have hUV' x : U' x -> V (regularity_lift U' f x).
  by move=> hx; rewrite hlift //; apply: hUV; exact: hU'U.
have hZ : is_inner_convex Z.
  by move=> z w hz hw s hs0 hs1; apply: hZc=> //; rewrite hs0 hs1.
have hKZ x : K x -> Z (regularity_lift U' f x).
  move=> hx; rewrite hlift; last exact: hKU'.
  by apply: hpsiZ; exact: hBoB (hKU' x hx).
have hfB (s : seq 'I_m) : (1 <= size s <= q.+2)%N ->
    ho_size_bound hY K rho delta (Dy U' f s) (F0 / rho ^+ (size s).-1).
  move=> hs; apply: ho_size_bound_le (hsize s hs) _.
  by apply: ler_wpM2r=> //; rewrite invr_ge0 exprn_ge0 // ltW.
set Smax := L * (1 + m%:R * F0).
have hSm p' : (2 <= p')%N -> (p' < q.+4)%N ->
    L + real_power rho delta * (L * H2) <= Smax.
  move=> _ _; rewrite /H2 /Smax le_eqVlt; apply/orP; left; apply/eqP.
  by field; exact: lt0r_neq0.
have hSm0 : 0 <= Smax by rewrite /Smax mulr_ge0 // addr_ge0 // mulr_ge0.
have halL p z : (2 <= p <= q.+4)%N -> Z z ->
    ZNG p (regularity_integrand_jet V G p z) <= L.
  move=> hp hz; apply: le_trans (hal p hp).
  by apply: halJ=> //; case/andP: hp.
have hA' x : U' x -> forall sigma tau : H, A x [tuple sigma; tau] =
    regularity_second V G ((0, 0), sigma) ((0, 0), tau)
      (regularity_lift U' f x).
  by move=> hx sigma tau; rewrite hlift // hA //; exact: hU'U.
set BA := ho_homog_entry_bound q L F0.
have hBA0 : 0 <= BA by apply: ho_homog_entry_bound_ge0.
have hAo (q1 q2 : I) : ho_order_bound hS U' K rho delta q.+1
    (fun y => (A y [tuple Er q1; Er q2] : R^o)) BA.
  exact: (ho_homog_entry_order_bound (alpha := fun=> L) hrho hKU' hInt hfq
    hfB hG hcyl hUV' hZV hZ hKZ (fun=> hL) halL hH2 hF00 hSm hSm0 q1 q2 hA'
    (leqnn _) (ltnSn _)).
(* Omega_(i) = 0 *)
have hG2 : norm_class GP GS V G 2 := norm_class_lower (isT : (2 <= q.+4)%N) hG.
have hO1 (i : 'I_m) : ho_order_bound hH U' K rho delta q.+1
    (regularity_omega V G U' f A [:: i]) 0.
  apply: (ho_order_bound_agree hKU' _
    (@ho_order_bound_zero R m _ _ hH U' K rho delta q.+1 hrho hKU' hInt)).
  move=> x hx; apply/esym/eqP.
  have := regularity_omega_first_value V G U' f A i x
    (regularity_omega V G U' f A [:: i] x).
  rewrite (ho_homogeneous_omega_first hG2 hcyl hUV' i _ hx).
  by move=> /eqP; rewrite (inner_self_eq0 hH).
(* the order bounds of the partials D_s f *)
have hDs (s : seq 'I_m) : (1 <= size s <= q.+2)%N ->
    ho_order_bound hY U' K rho delta (q.+2 - size s) (Dy U' f s)
      (rho * F / rho ^+ size s).
  by move=> hs; exact: ho_step_order_bounds hrho hKU' hInt hfq hsize s hs.
(* the coefficients *)
have [S [hB [hS0 [_ [_ [hHB hEe]]]]]] := ho_E_split (ltW hrho) hd0 hBU hfin.
have hEeq : E = S + real_power rho delta * hB by move: hE; rewrite hEe=> -[].
have [ha3 [hell hAh]] := ho_homog_coefficient hc hyp hcyl hHB.
have hBr' : B b r' `<=` B b rho by move=> x hx; exact: le_trans hx (ltW hr'rho).
have hAh' : elliptic_coefficient_holder_bound (B b r') A delta
    (alpha 3%N * hB).
  have [h0 hh] := hAh; split=> // x y hx hy.
  exact: hh x y (hBr' x hx) (hBr' y hy).
have hr'0 : 0 < r' := lt_trans hr0 (lt_trans hrr2 hr2r').
have hsmall : real_power r' delta * (alpha 3%N * hB) <=
    Num.min eps0 (c / 4).
  apply: le_trans hsm.
  have hp : real_power r' delta <= real_power rho delta.
    exact: real_power_monotone (ltW hr'0) (ltW hr'rho) hd0.
  have hpB : real_power rho delta * hB <= E by rewrite hEeq lerDr.
  have hB0 : 0 <= hB := hHB.1.
  rewrite mulrCA; apply: ler_wpM2l=> //.
  apply: le_trans hpB; apply: ler_wpM2r=> //.
(* the step estimate *)
have hrF0 : 0 <= rho * F by rewrite mulr_ge0 // ltW.
have hstep := hEst q V G U' f A b r r2 r' rho1 rho (alpha 3%N * hB) 0 BA
  (rho * F) hyp' hfQ hKU' hr0 hrr2 hr2r' hr'rho1 hrho htr (lexx 0) hBA0 hrF0
  hAo hO1 hDs (fun x hx => hell x (hBr' x hx)) hAh' hsmall.
have hr2U : Bo b r2 `<=` U'.
  by move=> x hx; apply: hKU'; exact: lt_trans hx (lt_trans hr2r' hr'rho1).
set Bst := Gam * ho_step_partial_bound m k (r' - r) (BA / rho)
  (ho_omega_bound m k rho 0 BA (rho * F) q.+2 q.+1 / rho)
  (rho * F / rho ^+ q.+1 / rho).
have hJ := @ho_step_jet_estimate R m k U' f q.+1 b r r2 (r' - r) rho delta
  Bst hInt hfQ hr2U hr0 hrr2 htau0 (ltW hrho) (fun i s hs => (hstep i s hs).2).
rewrite /ho_derivative_term.
apply: le_trans (lee_wpmul2l (x := (rho ^+ q.+2)%:E) _ hJ) _.
  by rewrite lee_fin exprn_ge0 // ltW.
rewrite -EFinM lee_fin.
exact: ho_homog_step_arith (ltW hGam) hrho hF0 hBA0 hd0 (ltW hd1) htau0 htr
  hrt.
Qed.
End HoHomogStep.
