(** MK2.tex, thm:ho, proof of (est) for q >= 3, ll. 2962–3050, and
    lem:ho:tower, ll. 2575–2640 (eq:tower:nu-bounds, eq:tower:uniform),
    with Federer (1969), 5.2.15, p. 558, and 5.2.14, p. 552: the
    quantitative step for one partial derivative, in parametric form.

    - [ho_step_partial_bound]: the number
        tau^-1 m B_g + 2 B_Om + 3 (m k)^2 B_A m B_g.
    - [ho_step_partial_estimate]: suppose g solves the linear system
        int <D theta (.) D g, A> = int D theta . Omega
      on an open set U containing U(b, rho1), the coefficient entries,
      Omega and g are of class 1 on U, and on U(b, rho1) the partials
      D_i <E_r o E_r', A(.)>, D_i Omega and the D_j g have size bounds
      B_A, B_Om, B_g with weight t (sup + t^delta h_delta). If the
      forms A(x), x in B(b, r'), have the ellipticity bound c and norm
      at most M, and r'^delta h_delta(A|B(b, r')) <= min{eps_0, c/4},
      then for 0 < r < r2 < r' < rho1 with r' - r <= t, the partial
      D_i g is of class 1 on U(b, r2) and its differential has the
      scaled norm on B(b, r) with weight r' - r at most
      Gamma [ho_step_partial_bound] (r' - r), with Gamma depending only
      on m, k, delta, c, M and the constants of 5.2.14.

    - [ho_step_omega_estimate]: the instance g = D_s f, Omega = Omega_s
      (Federer 5.2.15(8)), size s = q + 1, under 5.2.15(1)–(6) at order
      q + 3 with f of class q + 3 on U: the size bounds come from
      order bounds of the coefficient entries (B_A), of the Omega_(i)
      (B_1) and of the D_s f (B_f / t^(size s)) via
      [ho_omega_order_bound] (HoOmegaBound.v).
    - [ho_scaled_norm_bounds], [ho_scaled_norm_agree]: sup and Hölder
      bounds from a bound of the scaled norm; dependence on K only.
    - [ho_step_jet_estimate]: such bounds Bstep for all D_i D_s f,
      size s = q, give the bound
        m^(q+2) sum_t (Bstep + rho^delta Bstep / tau^delta)
      of the scaled norm, with weight rho, of D^(q+2) f on B(b, r)
      (MK2 l. 2740, HoJetPartials.v). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal ereal topology lra ring.
From Federer Require Import Hom Bilinear TensorUP GrassmannAbbreviations
  FiniteCoordinates EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanRankOneInner InnerProductUP InnerNorm InnerNormInequalities
  InnerMetric HilbertFormCompactness ScalarInnerProduct RealNormUP NormMetric
  NormDifferentialUP NormDifferentialLocal NormClassOneUP NormRegularity
  NormBoundedLinearTopology
  NormRegularityOperations CoveringFamilyUP MetricClosedBalls SymmetricForms
  SymmetricOperatorNorm EllipticSymbolOperator EllipticSystemForms
  EllipticEnergyComparison EllipticInwardBalls ClassOneWeakHarmonic RealPower
  HolderConstant HolderConstantCalculus CurrentMapDifferential
  FrozenSystemStatements
  ContinuousMultilinearSealed RegularityStatement RegularityJetPartials
  RegularityJetRecursion RegularityJetZero RegularityLinearCalculus
  RegularityLinearStep RegularitySetup RegularityQ2Tools RegularityQ2Local
  RegularityHolderStep RegularityEquationRestrict DifferenceQuotientBasics
  RegularityVectorWeakLimit RegularityHolderTwoLocal RegularityLinearLocal
  HoJetPartials RegularityLinearBallData RegularityLinearLocalBall
  HoStatement HoScaledNormLaws HoOrderBound HoOmegaBound
  HoLinearStepEstimate RegularityOmegaClasses RegularityOmegaOrder
  RegularityEquationAll RegularityOmega ProductInner RegularityHomColumns.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HoScaledNormAgree.
Variables (R : realType) (T : metricType R) (V : lmodType R).
Variables (B : V -> V -> R) (hB : is_inner_product B).
Local Notation W := (inner_metric_space hB).

(** Source for [ho_scaled_norm_agree]: MK2 mr:H:cited, l. 2290: the
    scaled norm on K depends only on the values on K. *)
Lemma ho_scaled_norm_agree (N : W -> R) (u v : T -> W) (K : set T)
    (t delta : R) :
  (forall x, K x -> u x = v x) ->
  @ho_scaled_norm R T W N u K t delta = @ho_scaled_norm R T W N v K t delta.
Proof.
move=> huv; rewrite /ho_scaled_norm (holder_constant_agree delta huv).
congr (_ + _)%E; congr ereal_sup; apply: funext=> z; apply: propext.
by split=> [[x hx <-]|[x hx <-]]; exists x=> //; rewrite huv.
Qed.
End HoScaledNormAgree.

Section HoStepEstimate.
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
Local Notation GH := (inner_norm_real_norm hH).
Local Notation GSi := (inner_norm_real_norm hS).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation NS := (fun t : R^o => `|t|).
Local Notation T := (inner_metric_space hX).
Local Notation NT := (real_norm_metric_space GX).
Local Notation TY := (inner_metric_space hY).
Local Notation TH := (inner_metric_space hH).
Local Notation TS := (inner_metric_space hS).
Local Notation D := (@current_map_differential R m k).
Local Notation Bo := (@metric_open_ball R T).
Local Notation Bc := (@metric_closed_ball R T).
Local Notation e := (@coordinate_basis R m).
Local Notation ey := (@coordinate_basis R k).
Local Notation I := ('I_m * 'I_k)%type.
Local Notation E := (fun q : I => euclidean_rank_one_hom (e q.1) (ey q.2)).
Local Notation efv := (@elliptic_form_value R H).
Local Notation hXY := (product_inner_productP hX hY).
Local Notation hP := (product_inner_productP hXY hH).
Local Notation P := ((X * Y) * H)%type.
Local Notation NI := (#|{: I}|%:R : R).
Local Notation Dy := (regularity_partial hY).
Local Notation DH := (regularity_partial hH).
Local Notation Dsc := (regularity_partial hS).

(** Source for [ho_step_partial_bound]: MK2 eq:H:concl, l. 2393, with
    the bounds eq:tower:nu-bounds, l. 2620: the bound
    tau^-1 g0 + (o1 + a1 g0) + tau^delta (o2 + a2 g0 + a1 g1) for
    g0 = m B_g, o1 = B_Om, a1 = (m k)^2 B_A and tau <= t. *)
Definition ho_step_partial_bound (tau BA BOm Bg : R) : R :=
  tau^-1 * (Bg *+ m) + 2 * BOm + 3 * (NI * (NI * BA)) * (Bg *+ m).

(** Source for [ho_step_partial_estimate]: MK2 thm:ho, proof of (est),
    ll. 2995–3040, and lem:ho:tower, ll. 2575–2640, with lem:H,
    l. 2358; Federer 5.2.15, p. 558, and 5.2.14, p. 552. *)
Theorem ho_step_partial_estimate (c M delta eps0 Gamma0 : R) :
  @federer_5_2_14_conclusion R m k c M delta eps0 Gamma0 ->
  0 < c -> c <= M -> 0 < delta -> delta <= 1 ->
  exists Gamma : R, 0 < Gamma /\
  forall (U : set X) (A : X -> S_m H R^o 2) (Om : X -> H) (g : X -> Y)
      (i : 'I_m) (b : T) (r r2 r' rho1 t h BA BOm Bg : R),
    (forall y, U y -> norm_domain_interior NX U y) ->
    Bo b rho1 `<=` U ->
    0 < r -> r < r2 -> r2 < r' -> r' < rho1 -> 0 < t -> r' - r <= t ->
    (forall tau sigma : H, norm_class GX GSi U
      (fun y => (A y [tuple tau; sigma] : R^o)) 1) ->
    norm_class GX GH U Om 1 -> norm_class GX GY U g 1 ->
    0 <= BA -> (forall q q' : I, ho_size_bound hS (Bo b rho1) t delta
      (Dsc U (fun y => (A y [tuple E q; E q'] : R^o)) [:: i]) BA) ->
    0 <= BOm -> ho_size_bound hH (Bo b rho1) t delta (DH U Om [:: i]) BOm ->
    0 <= Bg ->
    (forall j : 'I_m,
      ho_size_bound hY (Bo b rho1) t delta (Dy U g [:: j]) Bg) ->
    (forall x, Bc b r' x -> is_strong_ellipticity_bound (A x) c /\
      (symmetric_operator_norm GH.1 NS (A x) <= M%:E)%E) ->
    elliptic_coefficient_holder_bound (Bc b r') A delta h ->
    real_power r' delta * h <= Num.min eps0 (c / 4) ->
    regularity_weak_equation U A Om g ->
    norm_class GX GY (Bo b r2) (Dy U g [:: i]) 1%N /\
    (@ho_scaled_norm R T TH NH (D (Bo b r2) (Dy U g [:: i]) : T -> TH)
      (Bc b r) (r' - r) delta <=
      (Gamma * ho_step_partial_bound (r' - r) BA BOm Bg)%:E)%E.
Proof.
move=> h5214 hc hcM hd0 hd1.
have [Gamma [hG hstep]] := ho_linear_step_estimate h5214 hc hcM hd0 hd1.
exists Gamma; split=> // U A Om g i b r r2 r' rho1 t h BA BOm Bg hUint hBoU
  hr hrr2 hr2r' hr'rho ht htau hA1 hOm1 hg1 hBA0 hBA hBOm0 hBOm hBg0 hBg
  hEll hAH hsmall hEq.
have hInt (s : R) y : Bo b s y -> norm_domain_interior NX (Bo b s) y.
  exact: elliptic_euclidean_ball_interior.
have hsc (s : R^o) : inner_norm hS s = `|s| := scalar_inner_normE s.
have htp : 0 < real_power t delta := real_power_gt0 delta ht.
pose tau := r' - r.
have htau0 : 0 < tau by rewrite /tau subr_gt0; exact: lt_trans hrr2 hr2r'.
have hpt : real_power tau delta <= real_power t delta.
  exact: real_power_monotone (ltW htau0) htau hd0.
have hq : real_power tau delta / real_power t delta <= 1.
  by rewrite ler_pdivrMr // mul1r.
have hq0 : 0 <= real_power tau delta / real_power t delta.
  by rewrite divr_ge0 // ?real_power_nonnegative // ltW.
(* the form D_i A *)
pose dA := regularity_linear_partial_form U A i.
pose a1 := NI * (NI * BA).
pose a2 := NI * (NI * (BA / real_power t delta)).
have [hdAb hdAH] := ho_partial_form_bounds ht hBoU hBA0 hA1 hBA.
have ha10 : 0 <= a1 by rewrite /a1 !mulr_ge0.
have hAfield (tau' sigma : H) : exists L : X -> Hom X R^o,
    is_norm_class_one_field NX NS (Bo b rho1)
      (fun y => (efv (A y) tau' sigma : R^o)) L /\
    forall x, Bo b rho1 x -> L x (e i) = efv (dA x) tau' sigma.
  have hcl : norm_class GX GS U
      (fun y => (A y [tuple tau'; sigma] : R^o)) 1.
    exact/regularity_scalar_class.
  move/norm_class_firstP: hcl=> [L hL].
  exists L; split.
    exact: regularity_class_one_field_open_subset hL hBoU (@hInt rho1).
  move=> x hx; have hxU := hBoU x hx.
  have -> : efv (dA x) tau' sigma =
      Dsc U (fun y => (A y [tuple tau'; sigma] : R^o)) [:: i] x.
    exact: regularity_linear_partial_formE.
  apply/esym/regularity_partial_first.
  apply/regularity_scalar_differential.
  exact: norm_class_one_differential hL _ hxU.
(* the field of Omega *)
pose dOm := DH U Om [:: i].
have [hdOmb hdOmH] := ho_size_bound_parts ht hBOm.
have hOmfield : exists L : X -> Hom X H,
    is_norm_class_one_field NX NH (Bo b rho1) Om L /\
    forall x, Bo b rho1 x -> L x (e i) = dOm x.
  move/norm_class_firstP: hOm1=> [L hL].
  exists L; split.
    exact: regularity_class_one_field_open_subset hL hBoU (@hInt rho1).
  move=> x hx; apply/esym/regularity_partial_first.
  exact: norm_class_one_differential hL _ (hBoU x hx).
(* the data of g *)
pose g0 := Bg *+ m.
pose g1 := (Bg / real_power t delta) *+ m.
have hg00 : 0 <= g0 by rewrite /g0 mulrn_wge0.
have hgrho : norm_class GX GY (Bo b rho1) g 1%N.
  exact: norm_class_one_open_subset hg1 hBoU (@hInt rho1).
have hDg x : Bo b rho1 x -> D (Bo b rho1) g x = D U g x.
  by move=> hx; exact: current_map_differential_open_subset hg1 hBoU
    (hInt rho1 x hx).
have hDgj j x : U x -> D U g x (e j) = Dy U g [:: j] x.
  by move=> hx; rewrite (regularity_partial_first_euclidean (k := 1)).
have hgparts j := ho_size_bound_parts ht (hBg j).
have hsum (a : R) : \sum_(j < m) a = a *+ m.
  by rewrite sumr_const card_ord.
have hgb0 x : Bo b rho1 x -> NH (D (Bo b rho1) g x) <= g0.
  move=> hx; rewrite hDg //.
  apply: le_trans (regularity_hom_norm_columns _) _.
  rewrite /g0 -hsum; apply: ler_sum=> j _; rewrite hDgj; last exact: hBoU.
  exact: (hgparts j).1 x hx.
have hgH : is_holder_bound (Bo b rho1) (D (Bo b rho1) g : T -> TH) delta g1.
  split; first by rewrite /g1 mulrn_wge0 // divr_ge0 // ltW.
  move=> x y hx hy.
  rewrite inner_metric_distanceE (hDg x hx) (hDg y hy).
  apply: le_trans (regularity_hom_norm_columns _) _.
  rewrite /g1 -hsum mulr_suml; apply: ler_sum=> j _.
  rewrite regularity_hom_subE hDgj; last exact: hBoU.
  rewrite hDgj; last exact: hBoU.
  by have := ((hgparts j).2).2 x y hx hy; rewrite !inner_metric_distanceE.
(* the equation on U(b, rho1) *)
have hEqrho : regularity_weak_equation (Bo b rho1) A Om g.
  exact: regularity_weak_equation_restrict hBoU (@hInt rho1) hUint hg1 hEq.
have [hcl hest] := hstep A dA Om dOm g i b r r2 r' rho1 h a1 a2 BOm
  (BOm / real_power t delta) g0 g1 hr hrr2 hr2r' hr'rho hAfield ha10 hdAb
  hdAH hOmfield hBOm0 hdOmb hdOmH hgrho hg00 hgb0 hgH hEll hAH hsmall hEqrho.
have hr2sub : Bo b r2 `<=` Bo b rho1.
  move=> z; rewrite /metric_open_ball /= => hz.
  by apply: lt_trans hz _; exact: lt_trans hr2r' hr'rho.
have hagree y : Bo b r2 y -> D (Bo b rho1) g y (e i) = Dy U g [:: i] y.
  move=> hy; have hy1 := hr2sub y hy.
  by rewrite hDg // hDgj //; exact: hBoU.
have hcl' : norm_class GX GY (Bo b r2) (Dy U g [:: i]) 1%N.
  exact: norm_class_domain_agreement hagree hcl.
split=> //.
have hrsub : Bc b r `<=` Bo b r2.
  move=> z; rewrite /metric_closed_ball /metric_open_ball /= => hz.
  exact: le_lt_trans hz hrr2.
rewrite (@ho_scaled_norm_agree R T _ _ hH NH _
  (D (Bo b r2) (fun x => D (Bo b rho1) g x (e i)) : T -> TH)); last first.
  move=> x hx.
  by rewrite (regularity_differential_agree_value hcl hagree) //;
    exact: hrsub.
apply: le_trans hest _.
rewrite lee_fin ler_pM2l // /ho_step_partial_bound -/tau -/a1 -/g0.
set p := real_power tau delta; set sd := real_power t delta.
have ha2 : a2 = a1 / sd by rewrite /a2 /a1 !mulrA.
have hg1e : g1 = g0 / sd by rewrite /g1 /g0 mulrnAl.
rewrite ha2 hg1e.
have -> : p * (BOm / sd + (a1 / sd * g0 + a1 * (g0 / sd))) =
    p / sd * (BOm + 2 * a1 * g0) by ring.
have hX0 : 0 <= BOm + 2 * a1 * g0 by rewrite addr_ge0 // !mulr_ge0.
have hle := ler_piMl hX0 hq.
have -> : tau^-1 * g0 + 2 * BOm + 3 * a1 * g0 =
    tau^-1 * g0 + (BOm + a1 * g0) + (BOm + 2 * a1 * g0) by ring.
by rewrite lerD2l.
Qed.

(** Source for [ho_scaled_norm_bounds]: MK2 mr:H:cited, l. 2290: a
    finite bound B of the scaled norm on K, K x0, gives the sup bound B
    and the Hölder bound B / t^delta. *)
Lemma ho_scaled_norm_bounds (v : T -> TH) (K : set T) (t delta B : R)
    (x0 : T) :
  K x0 -> 0 < t ->
  (@ho_scaled_norm R T TH NH v K t delta <= B%:E)%E ->
  (forall x, K x -> NH (v x) <= B) /\
  is_holder_bound K v delta (B / real_power t delta).
Proof.
move=> hx0 ht hB.
have hP : 0 < real_power t delta := real_power_gt0 delta ht.
split=> [x hx|].
  by rewrite -lee_fin; apply: le_trans hB; exact: ho_scaled_norm_ge_value.
apply: holder_constant_finite_bound.
have h := @ho_scaled_norm_ge_holder R T TH NH v K t delta x0
  (inner_norm_nonnegative hH) hx0.
have h1 := le_trans h hB.
have h0 := holder_constant_nonnegative K v delta.
move: h1 h0; case: (holder_constant K v delta)=> [h'| |] //=.
- by rewrite -EFinM !lee_fin ler_pdivlMr // mulrC.
- by rewrite mulry gtr0_sg // mul1e leye_eq.
Qed.

(** Source for [ho_step_jet_estimate]: MK2 thm:ho, proof of (est),
    ll. 3030–3040, and lem:ho:tower, l. 2740, with Federer 3.1.11,
    p. 223: bounds Bstep of the scaled norms (weight tau) of the
    differentials of the D_i D_s f, size s = q, on B(b, r) give the
    bound of the scaled norm of D^(q+2) f with weight rho:
      m^(q+2) sum_t (Bstep + rho^delta Bstep / tau^delta). *)
Lemma ho_step_jet_estimate (U : set X) (f : X -> Y) (q : nat) (b : T)
    (r r2 tau rho delta Bstep : R) :
  (forall y, U y -> norm_domain_interior NX U y) ->
  norm_class GX GY U f q.+2 -> Bo b r2 `<=` U -> 0 < r -> r < r2 ->
  0 < tau -> 0 <= rho ->
  (forall (i : 'I_m) (s : seq 'I_m), size s = q ->
    (@ho_scaled_norm R T TH NH (D (Bo b r2) (Dy U (Dy U f s) [:: i]))
      (Bc b r) tau delta <= Bstep%:E)%E) ->
  (@ho_scaled_norm R T (ho_jet_metric R m k q.+2)
    (@ContinuousMultilinear.norm R q.+2 X Y NX NY GX GY)
    (regularity_jet hY U f q.+2 : T -> ho_jet_metric R m k q.+2)
    (Bc b r) rho delta <=
    ((m ^ q.+2)%:R * \sum_(t : {ffun 'I_q.+2 -> 'I_m})
      (Bstep + real_power rho delta * (Bstep / real_power tau delta)))%:E)%E.
Proof.
move=> hUint hf hBoU hr hrr2 htau hrho hB.
have hInt (s : R) y : Bo b s y -> norm_domain_interior NX (Bo b s) y.
  exact: elliptic_euclidean_ball_interior.
have hKsub : Bc b r `<=` Bo b r2.
  move=> z; rewrite /metric_closed_ball /metric_open_ball /= => hz.
  exact: le_lt_trans hz hrr2.
have hKU : Bc b r `<=` U by move=> z hz; exact: hBoU (hKsub z hz).
have hb : Bc b r b by rewrite /metric_closed_ball /= mdistxx ltW.
(* the decomposition of a word *)
have hword (t : {ffun 'I_q.+2 -> 'I_m}) : exists (j i : 'I_m) (s : seq 'I_m),
    size s = q /\ [seq t l | l <- enum 'I_q.+2] = j :: i :: s.
  have hsz : size [seq t l | l <- enum 'I_q.+2] = q.+2.
    by rewrite size_map size_enum_ord.
  move: hsz; case: [seq t l | l <- enum 'I_q.+2]=> [|j [|i s]] //= [hs].
  by exists j, i, s.
(* the value of a partial of order q + 2 *)
have hval (j i : 'I_m) (s : seq 'I_m) x : size s = q -> Bc b r x ->
    Dy U f (j :: i :: s) x =
      D (Bo b r2) (Dy U (Dy U f s) [:: i]) x (e j).
  move=> hs hx; have hxU := hKU x hx; have hx2 := hKsub x hx.
  have hfs : norm_class GX GY U (Dy U f s) 2.
    by apply: regularity_partial_seq_class; rewrite hs addn2.
  have hh2 : norm_class GX GY U (Dy U (Dy U f s) [:: i]) 1.
    by apply: regularity_partial_seq_class; exact: hfs.
  have hh1 : norm_class GX GY U (Dy U f (i :: s)) 1.
    by apply: regularity_partial_seq_class; rewrite /= hs addn1.
  rewrite regularity_partial_cons /=; first last.
  - exact: hxU.
  - by rewrite /= hs.
  rewrite (@regularity_partial_agree R m _ _ hY U (Dy U f (i :: s))
    (Dy U (Dy U f s) [:: i]) j x) //; last first.
    move=> y hy; apply: regularity_partial_cons=> //.
    by rewrite hs; exact: norm_class_lower hf.
  rewrite (regularity_partial_first_euclidean (k := 1)) //.
  by rewrite (current_map_differential_open_subset hh2 hBoU (hInt r2 x hx2)).
apply: ho_jet_scaled_partials hf hKU hrho _ _.
- move=> t x hx; have [j [i [s [hs ->]]]] := hword t.
  rewrite hval //; apply: le_trans (regularity_hom_column_le_norm _ _) _.
  exact: (ho_scaled_norm_bounds hb htau (hB i s hs)).1 x hx.
- move=> t; have [j [i [s [hs ->]]]] := hword t.
  have [h0 hH] := (ho_scaled_norm_bounds hb htau (hB i s hs)).2.
  split=> // x y hx hy.
  rewrite !hval // !inner_metric_distanceE -regularity_hom_subE.
  apply: le_trans (regularity_hom_column_le_norm _ _) _.
  by have := hH x y hx hy; rewrite inner_metric_distanceE.
Qed.
(** Source for [ho_step_omega_estimate]: MK2 thm:ho, proof of (est)
    for q >= 3, ll. 2995–3040 (the step from order q - 1 to q, here
    written q.+3), with lem:ho:tower, ll. 2575–2640, Federer 5.2.15(8),
    p. 554, and the proof on p. 558. On U(b, rho1) in U, with weight t:
    order-(q+1) bounds B_A of the coefficient entries and B_1 of the
    Omega_(i), and order-(q + 2 - size s) bounds B_f / t^(size s) of
    the D_s f, 1 <= size s <= q + 2, give for every s of size q + 1 the
    bound of the differential of D_i D_s f of [ho_step_partial_estimate]
    with B_A / t, [ho_omega_bound] / t and B_f / t^(q + 2). *)
Theorem ho_step_omega_estimate (c M delta eps0 Gamma0 : R) :
  @federer_5_2_14_conclusion R m k c M delta eps0 Gamma0 ->
  0 < c -> c <= M -> 0 < delta -> delta <= 1 ->
  exists Gamma : R, 0 < Gamma /\
  forall (q : nat) (V : set P) (G : P -> R^o) (U : set X) (f : X -> Y)
      (A : X -> S_m H R^o 2) (b : T) (r r2 r' rho1 t h B1 BA Bf : R),
    federer_5_2_15_hypotheses q.+3 V G U f delta A ->
    norm_class GX GY U f q.+3 ->
    Bo b rho1 `<=` U ->
    0 < r -> r < r2 -> r2 < r' -> r' < rho1 -> 0 < t -> r' - r <= t ->
    0 <= B1 -> 0 <= BA -> 0 <= Bf ->
    (forall q1 q2 : I, ho_order_bound hS U (Bo b rho1) t delta q.+1
      (fun y => (A y [tuple E q1; E q2] : R^o)) BA) ->
    (forall i : 'I_m, ho_order_bound hH U (Bo b rho1) t delta q.+1
      (regularity_omega V G U f A [:: i]) B1) ->
    (forall s : seq 'I_m, (1 <= size s <= q.+2)%N ->
      ho_order_bound hY U (Bo b rho1) t delta (q.+2 - size s)
        (Dy U f s) (Bf / t ^+ size s)) ->
    (forall x, Bc b r' x -> is_strong_ellipticity_bound (A x) c /\
      (symmetric_operator_norm GH.1 NS (A x) <= M%:E)%E) ->
    elliptic_coefficient_holder_bound (Bc b r') A delta h ->
    real_power r' delta * h <= Num.min eps0 (c / 4) ->
    forall (i : 'I_m) (s : seq 'I_m), size s = q.+1 ->
      norm_class GX GY (Bo b r2) (Dy U (Dy U f s) [:: i]) 1%N /\
      (@ho_scaled_norm R T TH NH (D (Bo b r2) (Dy U (Dy U f s) [:: i]))
        (Bc b r) (r' - r) delta <=
        (Gamma * ho_step_partial_bound (r' - r) (BA / t)
          (ho_omega_bound m k t B1 BA Bf q.+2 q.+1 / t)
          (Bf / t ^+ q.+1 / t))%:E)%E.
Proof.
move=> h5214 hc hcM hd0 hd1.
have [Gamma [hG hstep]] := ho_step_partial_estimate h5214 hc hcM hd0 hd1.
exists Gamma; split=> // q V G U f A b r r2 r' rho1 t h B1 BA Bf hyp hf
  hBoU hr hrr2 hr2r' hr'rho ht htau hB10 hBA0 hBf0 hA hO1 hDf hEll hAH
  hsmall i s hs.
have hUo : @open NT U := hyp.2.2.2.1.
have hUint y : U y -> norm_domain_interior NX U y.
  move=> hy; apply: (norm_domain_interior_neighbourhood GX U y).2.
  exact: open_nbhs_nbhs (conj hUo hy).
have hA1 (tau sigma : H) : norm_class GX GSi U
    (fun y => (A y [tuple tau; sigma] : R^o)) 1.
  by apply: norm_class_lower (regularity_coefficient_class hyp hf tau sigma).
have hAo q1 q2 : ho_order_bound hS U (Bo b rho1) t delta q.+2.-1
    (fun y => (A y [tuple E q1; E q2] : R^o)) BA by exact: hA.
have hs1 : (1 <= size s <= q.+2)%N by rewrite hs /= leqnSn.
have hOm := ho_omega_order_bound ht hBoU hUint hA1 hAo hDf hO1 hs1.
rewrite hs subSnn in hOm.
have hg := hDf s hs1; rewrite hs subSnn in hg.
(* the size bounds of the step *)
have hBA q1 q2 : ho_size_bound hS (Bo b rho1) t delta
    (Dsc U (fun y => (A y [tuple E q1; E q2] : R^o)) [:: i]) (BA / t).
  exact: ho_order_bound_size (ho_order_bound_partial i (hA q1 q2)).
have hBOm : ho_size_bound hH (Bo b rho1) t delta
    (DH U (regularity_omega V G U f A s) [:: i])
    (ho_omega_bound m k t B1 BA Bf q.+2 q.+1 / t).
  exact: ho_order_bound_size (ho_order_bound_partial i hOm).
have hBg j : ho_size_bound hY (Bo b rho1) t delta (Dy U (Dy U f s) [:: j])
    (Bf / t ^+ q.+1 / t).
  exact: ho_order_bound_size (ho_order_bound_partial j hg).
have hOm1 : norm_class GX GH U (regularity_omega V G U f A s) 1 :=
  ho_order_bound_class hOm.
have hg1 : norm_class GX GY U (Dy U f s) 1 := ho_order_bound_class hg.
have hEq : regularity_weak_equation U A (regularity_omega V G U f A s)
    (Dy U f s).
  apply: (@regularity_omega_weak_equation R m k q.+3 V G U f delta A hyp hf).
  by rewrite hs /= ltnW.
have htp : 0 < t ^+ q.+1 by rewrite exprn_gt0.
apply: (hstep U A (regularity_omega V G U f A s) (Dy U f s) i b r r2 r'
  rho1 t h) => //.
- by rewrite divr_ge0 // ltW.
- by apply: divr_ge0; [exact: ho_order_bound_ge0 hOm|exact: ltW].
- by rewrite !divr_ge0 // ltW.
Qed.
End HoStepEstimate.
