(** MK2.tex, thm:ho, proof of (est) for q >= 3, ll. 2961–3051, with
    Federer (1969), 5.2.15, pp. 554–558: the step from order q - 1 to
    order q, [ho_step_hypothesis] of HoTheorem.v, assuming the
    assertion of 5.2.14, p. 552, for the qualitative class of f.

    Proof. Write q + 3 for the order, U' = U(b, rho),
    rho_1 = rho_(q+2), r = rho_(q+3), d = rho_1 - r = rho 2^-(q+3),
    r_2 = r + d/3, r' = r + 2d/3 and K = U(b, rho_1). By
    [ho_conclusions_of_5_2_14] f is of class q + 3 on U', and
    [ho_hypotheses_federer] gives Federer's 5.2.15(1)–(6) on U'. The
    sum F of order q + 2 on B(b, rho_1) bounds the partials D_w f,
    1 <= size w <= q + 2, by F / rho^(size w - 1) on K
    ([ho_step_partial_size]); hence |Df| <= m F, h_delta(Df|K) <=
    m F / rho^delta, and h_delta(psi|K) <= H with
    rho^delta H = 2 rho (1 + 2 m F) + m F ([ho_lift_holder_ball]).
    With S_max = Lambda + Lambda rho^delta H, HoIngredientBounds.v
    gives the order-(q+1) bounds B_A of the entries of A and B_1 of the
    Omega_(i); [ho_step_order_bounds] gives those of the D_s f. The
    coefficients lie in W(c, M) ([ho_step_ellipticity]) and have the
    Hölder bound alpha_3 h_delta(psi|B(b, rho)) on B(b, r')
    ([ho_step_coefficient_holder]), small by (viii). The step estimate
    [ho_step_omega_estimate] and [ho_step_jet_estimate] bound the
    scaled norm of D^(q+3) f on B(b, r); [ho_step_arith] is the final
    count. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal ereal topology lra ring.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanHomInnerCharts InnerProductUP InnerNorm
  InnerMetric InnerConvex HilbertFormCompactness ProductInner
  ScalarInnerProduct RealNormUP NormMetric NormDifferentialUP
  NormClassOneUP NormRegularity CurrentMapDifferential SymmetricForms
  SymmetricOperatorNorm ContinuousMultilinearUP ContinuousMultilinearSealed
  CoveringFamilyUP MetricClosedBalls RealPower RealPowerSuccessor
  HolderConstant EllipticSystemForms FrozenSystemStatements
  DifferenceQuotientBasics RegularityStatement RegularityJetPartials
  RegularityQ2Bounds HoStatement HoLegendre HoScaledNormLaws
  HoQualitative HoQ2Setup HoOrderBound HoIngredientBounds HoStepEstimate
  HoTheoremArith HoTheoremSkeleton HoTheoremBase HoTheorem
  HoStepProofData HoStepProofArith.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HoStepProof.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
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
Local Notation TP := (real_norm_metric_space GP).
Local Notation TPi := (inner_metric_space hP).
Local Notation NS := (fun t : R^o => `|t|).
Local Notation D := (@current_map_differential R m k).
Local Notation B := (@metric_closed_ball R T).
Local Notation Bo := (@metric_open_ball R T).
Local Notation e := (@coordinate_basis R m).
Local Notation Dy := (regularity_partial hY).
Local Notation sum := (@ho_derivative_sum R m k).
Local Notation IP := ((('I_m + 'I_k) + ('I_m * 'I_k))%type).

(** Source for [ho_ge0]: nonnegativity of sums, products, quotients
    and powers of nonnegative reals (Federer 1.1, p. 8). *)
Local Ltac ho_ge0 := repeat first
  [ assumption | exact: ler0n | exact: ler01
  | exact: real_power_nonnegative | apply: exprn_ge0 | apply: mulrn_wge0
  | apply: divr_ge0 | apply: mulr_ge0 | apply: addr_ge0
  | rewrite invr_ge0 ].

(** Source for [ho_step_property_of_5_2_14]: MK2 thm:ho, proof of
    (est), ll. 2961–3051, with Federer 5.2.15, pp. 554–558, for the
    order q + 3; the constant is [ho_step_constant] of the constant
    Gamma of [ho_step_omega_estimate]. *)
Theorem ho_step_property_of_5_2_14 (c M delta eps0 Gamma0 : R) :
  federer_5_2_14_holds R m k ->
  @federer_5_2_14_conclusion R m k c M delta eps0 Gamma0 ->
  0 < c -> c < M -> 0 < delta -> delta < 1 ->
  exists Gam : R, 0 <= Gam /\ forall q : nat,
    @ho_step_property R m k c M delta (Num.min eps0 (c / 4)) q.+3
      (ho_step_constant m k q Gam).
Proof.
move=> h5214 hcon hc hcM hd0 hd1.
have [Gam [hGam hEst]] :=
  ho_step_omega_estimate hcon hc (ltW hcM) hd0 (ltW hd1).
exists Gam; split; first exact: ltW.
move=> q V G U f A b rho Z alpha E F hyp hE hsmall hF0 hsum.
have [hq [hVo [hG [hUo [hf [hfin [hUV [hEL [hA [hrho [hBU [hZV [hZc
  [hpsiZ [hal hUps]]]]]]]]]]]]]]] := hyp.
have hsum' : (sum f b rho (ho_radius rho q.+2) delta q.+2 <= F%:E)%E := hsum.
(* the ball U' = U(b, rho) *)
set U' := Bo b rho.
have hInt y : U' y -> norm_domain_interior NX U' y.
  exact: ho_open_ball_interior.
have hBoB : U' `<=` B b rho by move=> x hx; exact: ltW.
have hU'U : U' `<=` U by move=> x hx; exact: hBU (hBoB x hx).
have hfQ : norm_class GX GY U' f q.+3 :=
  (ho_conclusions_of_5_2_14 h5214 hc hd0 hd1 hyp).1.1.
have hf1 : norm_class GX GY U' f 1 := norm_class_lower (isT : 1 <= q.+3)%N hfQ.
have hyp' := ho_hypotheses_federer hc hd0 hd1 hyp.
have hDf x : U' x -> D U' f x = D U f x.
  by move=> hx; exact: current_map_differential_open_subset hf hU'U (hInt x hx).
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
have hbK : K b by rewrite /K /metric_open_ball /= mdistxx.
(* the partials of f on K *)
have hsize (w : seq 'I_m) : (1 <= size w <= q.+2)%N ->
    ho_size_bound hY K rho delta (Dy U' f w) (F / rho ^+ (size w).-1).
  move=> hw; have [hw1 hw2] := andP hw.
  apply: (ho_step_partial_size hrho (ltW hrho10) hrho1rho hKB).
    by apply: norm_class_lower hfQ; exact: leq_trans hw2 (leqnSn _).
  apply: le_trans hsum'.
  by have := ho_derivative_term_le_sum f b delta (ltW hrho) (ltW hrho10) hw;
    rewrite /rho1.
have hcol (i : 'I_m) x : K x -> Dy U' f [:: i] x = D U' f x (e i).
  by move=> hx; apply: ho_partial_ball_column=> //; exact: hKU'.
have hsz1 (i : 'I_m) : ho_size_bound hY K rho delta (Dy U' f [:: i]) F.
  by have := hsize [:: i] isT; rewrite /= expr0 divr1.
have [hDfS hDfH] := ho_step_differential_bounds hrho hF0 hcol hsz1.
(* the Hölder bound of psi on K *)
have hP0 : 0 < real_power rho delta := real_power_strictly_positive delta hrho.
set hD := m%:R * F / real_power rho delta.
have hHl := ho_lift_holder_ball hf1 hKU' hd0 (ltW hd1) (ltW hrho10) hDfH.
set Wp := 2 * rho * (1 + 2 * m%:R * F) + m%:R * F.
have hWp0 : 0 <= Wp.
  by rewrite /Wp addr_ge0 ?mulr_ge0 ?addr_ge0 ?mulr_ge0 // ltW.
set Hpsi := Wp / real_power rho delta.
have hHpsi : is_holder_bound (K : set T) (regularity_lift U' f : T -> TPi)
    delta Hpsi.
  have hM0 : 0 <= m%:R * F by rewrite mulr_ge0.
  have hpw1 : real_power rho delta <= real_power (2 * rho) delta.
    by apply: real_power_monotone=> //; [exact: ltW|lra].
  have hpw2 : real_power (2 * rho1) (1 - delta) <=
      real_power (2 * rho) (1 - delta).
    by apply: real_power_monotone; [lra|lra|lra].
  have hpw3 : real_power (2 * rho) delta * real_power (2 * rho) (1 - delta) =
      2 * rho.
    rewrite -real_power_add_exponents_positive; last by lra.
    by rewrite addrC subrK real_power_one_exponent //; lra.
  have hpw4 : real_power rho1 delta <= real_power rho delta.
    by apply: real_power_monotone=> //; exact: ltW.
  have hDb : NH (D U' f b) <= m%:R * F := hDfS b hbK.
  have hD0 : 0 <= hD by rewrite /hD divr_ge0 // ltW.
  have hhD : hD * real_power rho1 delta <= m%:R * F.
    apply: le_trans (ler_wpM2l hD0 hpw4) _.
    by rewrite /hD divfK // lt0r_neq0.
  have h2r : real_power (2 * rho1) (1 - delta) * real_power rho delta <=
      2 * rho.
    rewrite -hpw3 mulrC; apply: ler_pM=> //; exact: real_power_nonnegative.
  have hle : real_power (2 * rho1) (1 - delta) *
      (1 + (NH (D U' f b) + hD * real_power rho1 delta)) + hD <= Hpsi.
    have hA0 : 0 <= real_power (2 * rho1) (1 - delta) * real_power rho delta.
      by rewrite mulr_ge0 ?real_power_nonnegative.
    have hB0 : 0 <= 1 + (NH (D U' f b) + hD * real_power rho1 delta).
      apply: addr_ge0=> //; apply: addr_ge0.
        exact: inner_norm_nonnegative.
      by apply: mulr_ge0=> //; exact: real_power_nonnegative.
    have hBq : 1 + (NH (D U' f b) + hD * real_power rho1 delta) <=
        1 + 2 * m%:R * F.
      by rewrite -mulrA mulr2n mulrDl mul1r lerD2l; exact: lerD.
    have hPn : real_power rho delta != 0 := lt0r_neq0 hP0.
    have e : (real_power (2 * rho1) (1 - delta) *
        (1 + (NH (D U' f b) + hD * real_power rho1 delta)) + hD) *
        real_power rho delta =
        real_power (2 * rho1) (1 - delta) * real_power rho delta *
        (1 + (NH (D U' f b) + hD * real_power rho1 delta)) + m%:R * F.
      by rewrite /hD; field.
    rewrite /Hpsi ler_pdivlMr // e /Wp; apply: lerD=> //.
    exact: ler_pM hA0 hB0 h2r hBq.
  case: hHl=> h0 hh; split.
    by rewrite /Hpsi divr_ge0 // ltW.
  move=> x y hx hy; apply: le_trans (hh x y hx hy) _.
  by apply: ler_wpM2r=> //; exact: real_power_nonnegative.
have hPn : real_power rho delta != 0 := lt0r_neq0 hP0.
(* S_max *)
set Lam := ho_lambda rho alpha q.+3.
have hLam1 : 1 <= Lam := ho_lambda_ge1 rho alpha q.+3.
have hrLam : rho <= Lam := ho_lambda_radius rho alpha q.+3.
pose alpha' p := Num.max 0 (alpha p).
have halpha0' p : 0 <= alpha' p by rewrite /alpha' le_max lexx.
have hamax p : alpha p <= alpha' p by rewrite /alpha' le_max lexx orbT.
have halphaL p : (p <= q.+4)%N -> alpha' p <= Lam.
  move=> hp; rewrite /alpha' ge_max; apply/andP; split.
    exact: le_trans ler01 hLam1.
  exact: ho_lambda_alpha.
set Smax := Lam + Lam * Wp.
have hSm p' : (p' < q.+4)%N ->
    alpha' p' + real_power rho delta * (alpha' p'.+1 * Hpsi) <= Smax.
  move=> hp.
  have -> : real_power rho delta * (alpha' p'.+1 * Hpsi) = alpha' p'.+1 * Wp.
    by rewrite /Hpsi; field.
  rewrite /Smax; apply: lerD; first exact: halphaL (ltnW hp).
  by apply: ler_wpM2r=> //; exact: halphaL.
(* the data of HoIngredientBounds.v *)
have hKZ x : K x -> Z (regularity_lift U' f x).
  move=> hx; rewrite hlift; last exact: hKU'.
  by apply: hpsiZ; exact: hBoB (hKU' x hx).
have hUV' x : U' x -> V (regularity_lift U' f x).
  by move=> hx; rewrite hlift //; apply: hUV; exact: hU'U.
have hZconv : is_inner_convex Z.
  by move=> z w hz hw s hs0 hs1; apply: hZc=> //; rewrite hs0 hs1.
have hfJ : norm_class GX GY U' f q.+2 := norm_class_lower (leqnSn _) hfQ.
have hA' x : U' x -> forall sigma tau : H, A x [tuple sigma; tau] =
    regularity_second V G ((0, 0), sigma) ((0, 0), tau)
      (regularity_lift U' f x).
  by move=> hx sigma tau; rewrite hlift //; apply: hA; exact: hU'U.
set BJ := ho_jet_value_bound m k rho F Smax q.+1.
have hBAo := fun q1 q2 => ho_entry_order_bound hrho hKU' hInt hfJ hsize hG
  hUV' hZV hZconv hKZ halpha0' (fun p z hp hz => le_trans (hal p z hp hz)
  (hamax p)) hHpsi hF0 hSm q1 q2 hA' (leqnn q.+1) (ltnSn q.+3).
have hB1o := fun i => ho_omega_first_order_bound hrho hKU' hInt hfJ hsize hG
  hUV' hZV hZconv hKZ halpha0' (fun p z hp hz => le_trans (hal p z hp hz)
  (hamax p)) hHpsi hF0 hSm A i (leqnn q.+1) (ltnSn q.+3).
set NIP := #|{: IP}|%:R : R.
have hNIP : NIP = (m + k + m * k)%:R.
  by rewrite /NIP !card_sum card_prod !card_ord.
have hLam0 : 0 <= Lam := le_trans ler01 hLam1.
have hSm0 : 0 <= Smax by rewrite /Smax; ho_ge0.
have hBJ0 : 0 <= BJ by rewrite /BJ /ho_jet_value_bound; ho_ge0; exact: ltW.
set BA0 := NIP * (NIP * BJ).
set B10 := (m * k)%:R * (NIP * BJ + (NIP * (NIP * BJ) +
  k%:R * (2 ^+ q.+1 * (1 * F) * (NIP * (NIP * BJ))))).
have hBA0 : 0 <= BA0 by rewrite /BA0 /NIP; ho_ge0.
have hB10 : 0 <= B10 by rewrite /B10 /NIP; ho_ge0.
(* the coefficients on B(b, r') *)
have [S [hB [hS0 [hB0 [hSb [hHB hEe]]]]]] :=
  ho_E_split (ltW hrho) hd0 hBU hfin.
have hpsiH := ho_lift_holder_closed hf hBU hrho hd0 (ltW hd1) hS0 hSb hHB.
have [Kp [hKpE hKp0]] : exists Kp : R,
    holder_constant (B b rho) (regularity_lift U f : T -> TP) delta =
      Kp%:E /\ 0 <= Kp.
  have h1 := holder_constant_least_finite hpsiH.
  have h0 := holder_constant_nonnegative (B b rho)
    (regularity_lift U f : T -> TP) delta.
  move: h0 h1; case: (holder_constant _ _ _)=> [Kp| |] //.
  by rewrite !lee_fin=> h0 _; exists Kp.
have hKpH : is_holder_bound (B b rho) (regularity_lift U f : T -> TP)
    delta Kp by apply: holder_constant_finite_bound; rewrite hKpE.
have hsmall' : real_power rho delta * alpha 3%N * Kp <=
    Num.min eps0 (c / 4).
  by move: hsmall; rewrite /ho_smallness hKpE -EFinM lee_fin.
have hbB : B b rho b by rewrite /metric_closed_ball /= mdistxx ltW.
have ha3 : 0 <= alpha 3%N.
  apply: le_trans (hal 3%N _ isT (hpsiZ b hbB)).
  exact: regularity_jet_norm_nonnegative.
have hr'B x : B b r' x -> B b rho x.
  by move=> hx; apply: le_trans hx _; exact: ltW.
have hKp' : is_holder_bound (B b r') (regularity_lift U f : T -> TP)
    delta Kp.
  by case: hKpH=> h0 hh; split=> // x y hx hy; apply: hh; exact: hr'B.
have hAH := ho_step_coefficient_holder hG (isT : (3 <= q.+4)%N) hZV hZconv
  ha3 (fun y hy => hal 3%N y isT hy) (fun x hx => hpsiZ x (hr'B x hx))
  (fun x hx => hA x (hBU x (hr'B x hx))) hKp'.
have hsm' : real_power r' delta * (alpha 3%N * Kp) <= Num.min eps0 (c / 4).
  apply: le_trans hsmall'; rewrite mulrA.
  apply: ler_wpM2r=> //; apply: ler_wpM2r=> //.
  by apply: real_power_monotone=> //; [rewrite /r'; lra|exact: ltW].
have hEll x : B b r' x -> is_strong_ellipticity_bound (A x) c /\
    (symmetric_operator_norm (inner_norm_real_norm hH).1 NS (A x) <=
      M%:E)%E.
  move=> hx; have hxB := hr'B x hx.
  exact: ho_step_ellipticity hc (hA x (hBU x hxB)) (hpsiZ x hxB) hUps.
(* the step *)
have hDfo := ho_step_order_bounds hrho hKU' hInt hfJ hsize.
have hstep := hEst q V G U' f A b r r2 r' rho1 rho (alpha 3%N * Kp) B10 BA0
  (rho * F) hyp' hfQ hKU' hr0 hrr2 hr2r' hr'rho1 hrho htr hB10 hBA0
  (mulr_ge0 (ltW hrho) hF0) hBAo hB1o hDfo hEll hAH hsm'.
have hBor2 : Bo b r2 `<=` U'.
  by move=> x hx; exact: lt_trans hx (lt_trans hr2r' hr'rho).
have hJ := ho_step_jet_estimate hInt hfQ hBor2 hr0 hrr2 htau0 (ltW hrho)
  (fun i s hs => (hstep i s hs).2).
rewrite /ho_derivative_term /=.
apply: le_trans (lee_wpmul2l _ hJ) _; first by rewrite lee_fin exprn_ge0 // ltW.
rewrite -EFinM lee_fin.
apply: (@ho_step_arith R m k q Gam rho Lam F (r' - r) delta Smax BJ BA0 B10
  (ltW hGam) hrho hLam1 hrLam hF0 hd0 (ltW hd1) htau0 htr hrt erefl erefl).
- by rewrite /BA0 hNIP.
- by rewrite /B10 hNIP.
Qed.

(** Source for [ho_step_hypothesis_of_5_2_14]: MK2 thm:ho, proof of
    (est) for q >= 3, ll. 2961–3051, with Federer 5.2.15, pp. 554–558:
    the assertion of 5.2.14 implies [ho_step_hypothesis]. *)
Theorem ho_step_hypothesis_of_5_2_14 :
  federer_5_2_14_holds R m k -> @ho_step_hypothesis R m k.
Proof.
move=> h5214 c M delta eps0 Gamma0 hc hcM hd0 hd1 hcon q hq.
have [Gam [hG hP]] := ho_step_property_of_5_2_14 h5214 hcon hc hcM hd0 hd1.
rewrite -(subnK hq) addn3.
exists (ho_step_constant m k (q - 3) Gam); split; last exact: hP.
exact: ho_step_constant_ge0.
Qed.
End HoStepProof.
