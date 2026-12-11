(** MK2.tex, Theorem 6.29 [thm:ho] (homog) for q = 2, ll. 2844–2851,
    and its proof, ll. 3052–3070, with Federer (1969), 5.2.15,
    pp. 554–557: the bound Delta_0 E of the sum of order 2.

    - [ho_homog_omega_first_zero]: if G does not depend on its first
      two variables, then Omega_(i) = 0 on U(b, rho).
    - [ho_homog_two]: assuming 5.2.14, the property
      [ho_homog_property] at order 2 with the constant function
      Delta_0 = 2 m^2 + 72 m^4 Gamma, Gamma the number of
      [ho_homog_partial_estimate]. The summand of order 1 is at most
      2 m^2 E; the derivatives D_i f solve the system (8) with
      Omega_(i) = 0 on U(b, rho), so lem:H on B(b, rho_2) and
      U(b, 7 rho / 8) bounds |D D_i f|_(delta, B(b, rho_2), rho / 8)
      by 8 Gamma E / rho, and [ho_step_jet_estimate] gives the bound
      72 m^4 Gamma E of the summand of order 2. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal ereal topology lra ring.
From Federer Require Import Hom RealNormUP NormMetric InnerProductUP
  InnerProductLaws
  InnerNorm InnerNormInequalities InnerMetric HilbertFormCompactness
  ProductInner InnerConvex GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanHomInnerCharts NormDifferentialUP
  NormClassOneUP NormRegularity NormRegularityOperations
  ContinuousMultilinearSealed CoveringFamilyUP MetricClosedBalls
  SymmetricForms SymmetricOperatorNorm CurrentMapDifferential RealPower
  RealPowerDivision
  RealPowerExponentOrder HolderConstant HolderConstantCalculus
  EllipticSystemForms FrozenSystemStatements RegularityStatement
  RegularityEquationRestrict RegularityEquationAll RegularityLinearStep
  RegularityHolderCalculus RegularityJetRecursion RegularityJetPartials
  HoStatement HoScaledNormLaws HoQualitative HoQ2Setup HoJetPartials
  HoStepEstimate HoTheoremArith HoTheoremSkeleton HoTheoremBase
  HoHomogBall RegularityHomColumns.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HoHomogBase.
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
Local Notation GP := (inner_norm_real_norm hP).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation D := (@current_map_differential R m k).
Local Notation B := (@metric_closed_ball R T).
Local Notation Bo := (@metric_open_ball R T).
Local Notation e := (@coordinate_basis R m).
Local Notation Dy := (regularity_partial hY).
Local Notation sum := (@ho_derivative_sum R m k).

(** Source for [ho_homog_omega_first_zero]: MK2 thm:ho (homog),
    l. 2844, and its proof, l. 3053: by (Omega-1), Omega_(i)(x) is
    the vector representing a functional which vanishes when G does
    not depend on its first two variables. *)
Lemma ho_homog_omega_first_zero (q : nat) (V : set P) (G : P -> R^o)
    (U : set X) (f : X -> Y) (A : X -> S_m H R^o 2)
    (Om : seq 'I_m -> X -> H) :
  norm_class GP GS V G 2 ->
  (forall z w : P, V z -> V w -> z.2 = w.2 -> G z = G w) ->
  (forall x, U x -> V (regularity_lift U f x)) ->
  federer_5_2_15_omega q V G U f A Om ->
  forall (i : 'I_m) x, U x -> Om [:: i] x = 0.
Proof.
move=> hG hcyl hUV [_ [hOm1 _]] i x hx.
have := hOm1 i x (Om [:: i] x) hx.
rewrite (ho_homogeneous_omega_first hG hcyl hUV i (Om [:: i] x) hx).
by move=> /eqP; rewrite (inner_self_eq0 hH)=> /eqP.
Qed.

(** Source for [ho_homog_two]: MK2 thm:ho (homog) for q = 2,
    ll. 2844–2851, and its proof, ll. 3052–3070, with eps =
    min(eps_0, c/4) (MK2 lem:H, l. 2362). *)
Theorem ho_homog_two (c M delta eps0 Gamma0 : R) :
  federer_5_2_14_holds R m k ->
  @federer_5_2_14_conclusion R m k c M delta eps0 Gamma0 ->
  0 < c -> c < M -> 0 < delta -> delta < 1 ->
  exists C : R,
    @ho_homog_property R m k c M delta (Num.min eps0 (c / 4)) 2 (fun=> C).
Proof.
move=> h5214 hcon hc hcM hd0 hd1.
have [Gam [hGam hest]] := ho_homog_partial_estimate hcon hc (ltW hcM) hd0.
exists (2 * (m ^ 2)%:R + 72 * (m ^ 4)%:R * Gam).
move=> V G U f A b rho Z alpha E hyp hcyl hE hsm hE1.
have [hrho hBU] : 0 < rho /\ B b rho `<=` U.
  by case: hyp=> _ [_ [_ [_ [_ [_ [_ [_ [_ [hrho [hBU _]]]]]]]]]].
have hf : norm_class GX GY U f 1 by case: hyp=> _ [_ [_ [_ [hf _]]]].
have hfin : (holder_constant [set x : T | U x] (D U f : T -> TH) delta
    < +oo)%E.
  by case: hyp=> _ [_ [_ [_ [_ [hfin _]]]]].
have [hHC [Om hOm]] := ho_conclusions_of_5_2_14 h5214 hc hd0 hd1 hyp.
have [_ [_ [hG3 [_ [_ [_ [_ [_ [hUV _]]]]]]]]] :=
  ho_hypotheses_federer hc hd0 hd1 hyp.
have hG2 : norm_class GP GS V G 2 := norm_class_lower (isT : (2 <= 3)%N) hG3.
have hf2 : norm_class GX GY (Bo b rho) f 2 := hHC.1.
have hf1 := norm_class_lower (isT : (1 <= 2)%N) hf2.
have hsub : Bo b rho `<=` U by move=> x hx; apply: hBU; exact: ltW.
have hint := @ho_open_ball_interior R m b rho.
have [S [hB [hS0 [hB0 [hSb [_ hEe]]]]]] := ho_E_split (ltW hrho) hd0 hBU hfin.
have hSE : S <= E.
  move: hE; rewrite hEe=> -[<-]; rewrite lerDl.
  by rewrite mulr_ge0 // real_power_nonnegative.
have hEle : (ho_E U f b rho delta <= E%:E)%E by rewrite hE.
set r := ho_radius rho 2.
set r' := 7 / 8 * rho.
have hr0 : 0 < r := ho_radius_gt0 2 hrho.
have hr1 : r < rho by rewrite /r /ho_radius expr2; lra.
have hrr' : r < r' by rewrite /r /r' /ho_radius expr2; lra.
have hr'rho : r' < rho by rewrite /r'; lra.
have htau : r' - r = rho / 8 by rewrite /r /r' /ho_radius expr2; lra.
have htau0 : 0 < r' - r by rewrite subr_gt0.
have hsub' : Bo b r' `<=` Bo b rho by move=> x hx; exact: lt_trans hx hr'rho.
have h1 := ho_term_one_bound hrho hr1 hf hf1 hBU hEle.
(* the partials D_i f, of Hölder class 1 *)
have hHC0 : is_holder_jet_class hY (Bo b rho) (Dy (Bo b rho) f [::]) 2 delta.
  apply: (regularity_holder_class_agree hint hd0 _ hHC)=> x hx.
  by rewrite ho_partial_nil.
pose g (i : 'I_m) := Dy (Bo b rho) (Dy (Bo b rho) f [::]) [:: i].
have hgf (i : 'I_m) x : Bo b rho x -> Dy (Bo b rho) f [:: i] x = g i x.
  move=> hx; apply: (regularity_partial_agree i _ hf1 hx)=> y hy.
  by rewrite ho_partial_nil.
pose Bst := Gam * ((r' - r)^-1 * E + 0).
have hstep (i : 'I_m) (s : seq 'I_m) : size s = 0%N ->
    (@ho_scaled_norm R T TH NH
      (D (Bo b r') (Dy (Bo b rho) (Dy (Bo b rho) f s) [:: i]) : T -> TH)
      (B b r) (r' - r) delta <= Bst%:E)%E.
  case: s=> [|//] _.
  have hHCi := regularity_holder_partial i hHC0.
  have h8 := (hOm.1 [:: i] isT).2.
  have hEqi := (regularity_weak_equation_pairing A (Om [:: i])
    (Dy (Bo b rho) f [:: i]) (@ho_open_ball_norm_open R m b rho)).2 h8.
  have hEqg : regularity_weak_equation (Bo b rho) A (Om [:: i]) (g i).
    exact: (regularity_weak_equation_agree (hgf i)
      (regularity_class_partial i hf2) hEqi).
  have hOm0 x : Bo b rho x -> Om [:: i] x = 0.
    exact: ho_homog_omega_first_zero hG2 hcyl hUV hOm i x.
  have hOmB : is_holder_bound (Bo b r') (Om [:: i] : T -> TH) delta 0.
    split=> // x y hx hy.
    rewrite !hOm0; try exact: hsub'.
    by rewrite inner_metric_distanceE subrr inner_norm0 mul0r.
  have hOmc : norm_class_zero NX NH (Bo b r') (Om [:: i]).
    apply: holder_constant_class_zero (@ho_open_ball_interior R m b r') hd0 _.
    exact: le_lt_trans (holder_constant_least_finite hOmB) (ltry _).
  have hOmB' : is_holder_bound (B b r') (Om [:: i] : T -> TH) delta 0.
    split=> // x y hx hy.
    have hx' : Bo b rho x := le_lt_trans hx hr'rho.
    have hy' : Bo b rho y := le_lt_trans hy hr'rho.
    rewrite !hOm0 //.
    by rewrite inner_metric_distanceE subrr inner_norm0 mul0r.
  have hOms : (@ho_scaled_norm R T TH NH (Om [:: i] : T -> TH) (B b r')
      (r' - r) delta <= 0%:E)%E.
    have := @ho_scaled_norm_bound R T TH NH (Om [:: i] : T -> TH) (B b r')
      (r' - r) delta 0 0 _ (holder_constant_least_finite hOmB').
    rewrite mulr0 addr0; apply=> x hx.
    have hx' : Bo b rho x := le_lt_trans hx hr'rho.
    by rewrite hOm0 // inner_norm0.
  have hg0 x : Bo b r' x -> NY (g i x) <= E.
    move=> hx; have hx' := hsub' x hx.
    rewrite -hgf // (ho_partial_ball_column i hf hf1 hsub hx').
    apply: le_trans (regularity_hom_column_le_norm _ _) _.
    by apply: le_trans hSE; apply: hSb; exact: ltW.
  have := hest 2%N V G U f A b rho Z alpha E (g i) (Om [:: i]) r r' E 0
    hyp hcyl hE hsm hr0 hrr' hr'rho hHCi hEqg hOmc hg0 hOms.
  by [].
have hJ := @ho_step_jet_estimate R m k (Bo b rho) f 0 b r r' (r' - r) rho
  delta Bst hint hf2 hsub' hr0 hrr' htau0 (ltW hrho) hstep.
have hBst : rho * Bst = 8 * Gam * E.
  rewrite /Bst addr0 htau invf_div.
  by field; rewrite gt_eqF.
have hpow : real_power rho delta / real_power (r' - r) delta <= 8.
  have hp8 : 0 < real_power 8 delta by apply: real_power_strictly_positive.
  have hpr : 0 < real_power rho delta by apply: real_power_strictly_positive.
  rewrite htau real_power_division ?(ltW hrho) // invf_div mulrA.
  rewrite mulrC mulrA mulVf ?gt_eqF // mul1r.
  rewrite -[X in _ <= X](real_power_one_exponent (ler0n R 8)).
  by apply: real_power_exponent_order_above_one; [lra|exact: ltW].
have h2 : (ho_derivative_term f b rho r delta 2 <=
    (72 * (m ^ 4)%:R * Gam * E)%:E)%E.
  rewrite /ho_derivative_term expr1.
  apply: le_trans (lee_wpmul2l (x := rho%:E) _ hJ) _.
    by rewrite lee_fin ltW.
  rewrite ho_sum_ffun_const -EFinM lee_fin.
  have hBst0 : 0 <= Bst.
    rewrite /Bst addr0 !mulr_ge0 ?invr_ge0 ?(ltW hGam) ?(ltW htau0) //.
    by apply: le_trans hSE.
  have -> : rho * ((m ^ 2)%:R * ((m ^ 2)%:R * (Bst + real_power rho delta *
      (Bst / real_power (r' - r) delta)))) =
      (m ^ 4)%:R * (rho * Bst) *
        (1 + real_power rho delta / real_power (r' - r) delta).
    by rewrite !natrX; ring.
  rewrite hBst.
  have -> : 72 * (m ^ 4)%:R * Gam * E = (m ^ 4)%:R * (8 * Gam * E) * 9.
    by ring.
  apply: ler_wpM2l; first by rewrite !mulr_ge0 ?ler0n ?(ltW hGam) //;
    apply: le_trans hSE.
  by lra.
rewrite !ho_derivative_sum_recr {1}/ho_derivative_sum big_geq // add0e.
apply: le_trans (leeD h1 h2) _.
rewrite -EFinD lee_fin le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.
End HoHomogBase.
