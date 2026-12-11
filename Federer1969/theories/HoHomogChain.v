(** MK2.tex, Theorem 6.29 [thm:ho] (homog), proof, ll. 3060–3105,
    with Federer (1969), 3.1.11, pp. 219–223, and 5.2.15, p. 556:
    order bounds of the maps F p w x = <b_w, D^p G(psi(x))>, p >= 2,
    when G does not depend on its first two variables. Then the
    chain rule involves only the H components of the partials of psi,
    and the Hölder bound only the Hölder constant of the H component
    of psi; the numbers alpha_0, alpha_1 do not enter.

    - [ho_homog_family_expand]: sum_l c_l(v) F (p + 1) (w, l) x =
      <(b_w, v), D^(p+1) G(psi x)>.
    - [ho_homog_family_partial]: D_i (F p w) = sum_l c_l(d_i) F (p+1)
      (w, l) with d_i = (0, 0, (D_i psi)_2).
    - [ho_homog_family_size]: on K, F p w is bounded by alpha_p and
      has the Hölder bound alpha_(p+1) H, H a Hölder constant of the
      H component of psi on K.
    - [ho_homog_chain_partials], [ho_homog_family_order_bound]: the
      order-j bounds of F p w, p >= 2, from order bounds of the d_i.
    - [ho_homog_lift_direction_bound]: for psi = [x, f(x), Df(x)],
      the d_i = (0, 0, D D_i f) have the order-J bound m B_f / t.
    - [ho_homog_entry_order_bound]: the entries of the coefficients
      A have the order-j bound N^2 S_max (1 + N 2^j m B_f)^j
      (MK2 thm:ho, eq:ho:AO, l. 3020, in the homogeneous case). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal ereal topology lra ring.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates
  EuclideanRankOneInner MultilinearSuccessorArguments
  EuclideanInnerProduct EuclideanHomInnerCharts InnerProductUP InnerNorm
  InnerNormInequalities InnerMetric InnerConvex HilbertFormCompactness
  ProductInner ProductInnerPairRegularity ScalarInnerProduct RealNormUP
  NormDifferentialUP NormClassOneUP NormRegularity NormRegularityOperations
  ContinuousMultilinearUP ContinuousMultilinearNorm
  ContinuousMultilinearSealed PartialFunctionUP
  PartialFunctionExtensionSealed RealPower HolderConstant
  CurrentMapDifferential SymmetricForms NormHigherDifferential
  RegularityStatement
  RegularityJetPartials RegularityJetRecursion RegularityOmegaClasses
  RegularitySetup
  RegularityQ2Data RegularityLiftCalculus HoOrderBound HoOrderChain
  HoOrderJet HoOrderLift HoOmegaBound HoIngredientBounds HoHomogCylinder.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [ho_homog_chain_shift]: the recursive bound of
    HoOrderChain.v at p >= 2 uses only the values S p', p' >= 2. *)
Lemma ho_homog_chain_shift (R : realType) (S : nat -> R) (N : nat) (B : R)
    (j p : nat) :
  (2 <= p)%N ->
  ho_chain_bound S N B j p =
    ho_chain_bound (fun p' => if (p' < 2)%N then 0 else S p') N B j p.
Proof.
elim: j p=> [|j ih] p hp /=; first by rewrite ltnNge hp.
by rewrite ltnNge hp /= ih // (leq_trans hp).
Qed.

Section HoHomogChain.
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
Local Notation hXY := (product_inner_productP hX hY).
Local Notation hP := (product_inner_productP hXY hH).
Local Notation P := ((X * Y) * H)%type.
Local Notation NP := (inner_norm hP).
Local Notation GP := (inner_norm_real_norm hP).
Local Notation D := (@current_map_differential R m k).
Local Notation e := (@coordinate_basis R m).
Local Notation ey := (@coordinate_basis R k).
Local Notation DY := (regularity_partial hY).
Local Notation DP := (regularity_partial hP).
Local Notation hS := (scalar_inner_productP R).
Local Notation Ds := (regularity_partial hS).
Local Notation T := (inner_metric_space hX).
Local Notation TH := (inner_metric_space hH).
Local Notation NS := (fun t : R^o => `|t|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation ZG :=
  (fun j => @ContinuousMultilinear.space R j P R^o NP NS GP GS).
Local Notation evG :=
  (fun j => @ContinuousMultilinear.evaluation R j P R^o NP NS GP GS).
Local Notation ZNG :=
  (fun j => @ContinuousMultilinear.norm R j P R^o NP NS GP GS).
Local Notation hZG :=
  (fun j => @ContinuousMultilinear.laws R j P R^o NP NS GP GS).
Local Notation J V G j := (@PartialFunctionExtension.value P (ZG j)
  (@norm_higher_differential R P R^o NP NS GP GS ZG evG ZNG hZG V G j) 0).
Local Notation IP := ((('I_m + 'I_k) + ('I_m * 'I_k))%type).
Local Notation NI := #|{: IP}|.
Local Notation b := (@ho_lift_coordinate R m k).
Local Notation c := (@ho_lift_functional R m k).
Local Notation args := (ho_jet_arguments b).
Local Notation I := ('I_m * 'I_k)%type.
Local Notation E := (fun q : I => euclidean_rank_one_hom (e q.1) (ey q.2)).
Local Notation second := (@regularity_second R m k).

Variables (V : set P) (G : P -> R^o) (n : nat).
Hypothesis hG : norm_class GP GS V G n.
Hypothesis hcyl : forall z1 z2 : P, V z1 -> V z2 -> z1.2 = z2.2 ->
  G z1 = G z2.
Variables (U : set X) (psi : X -> P).
Hypothesis hpsi : norm_class GX GP U psi 1.
Hypothesis hUV : forall x, U x -> V (psi x).
Local Notation family := (ho_jet_family hP b V G psi).
Local Notation d i x := (((0, 0), (DP U psi [:: i] x).2) : P).

(** Source for [ho_homog_family_expand]: Federer 3.1.11, p. 219, and
    1.7.9, p. 35: expanding v = sum_l c_l(v) b_l in the last argument
    of D^(p+1) G(psi x). *)
Lemma ho_homog_family_expand (p : nat) (w : seq 'I_NI) (v : P) (x : X) :
  (p < n)%N -> U x ->
  \sum_(l < NI) c l v *: family p.+1 (rcons w l) x =
    evG p.+1 (multilinear_successor_arguments (args p w) v)
      (J V G p.+1 (psi x)).
Proof.
move=> hp hx.
have [L [_ hLe]] := ho_jet_evaluation_differential hG (args p w) hp (hUV hx).
symmetry; rewrite -hLe [in L _](ho_lift_coordinate_span v).
rewrite -hom_as_linearE linear_sum; apply: eq_bigr=> l _.
rewrite linearZ /= -[hom_as_linear L _]/(L _) hLe.
by rewrite /ho_jet_family ho_jet_arguments_rcons.
Qed.

(** Source for [ho_homog_family_partial]: MK2 thm:ho (homog), proof,
    l. 3060, with Federer 3.1.1, p. 210, and 3.1.11, pp. 219–223: the
    chain rule D_i (F p w) = sum_l c_l(d_i) F (p + 1) (w, l), where
    d_i = (0, 0, (D_i psi)_2). *)
Lemma ho_homog_family_partial (p : nat) (w : seq 'I_NI) (i : 'I_m)
    (x : X) :
  (p < n)%N -> U x ->
  Ds U (family p w) [:: i] x =
    \sum_(l < NI) c l (d i x) *: family p.+1 (rcons w l) x.
Proof.
move=> hp hx.
rewrite (ho_jet_family_partial (@ho_lift_coordinate_span R m k) hG hpsi hUV
  w i hp hx).
rewrite !ho_homog_family_expand //.
have := ho_homog_jet_direction hG hcyl (args p w) (DP U psi [:: i] x) hp
  (hUV hx).
by rewrite /regularity_integrand_jet.
Qed.

Variables (K : set X) (Z : set P) (t delta H2 : R) (alpha : nat -> R).
Hypothesis hZV : Z `<=` V.
Hypothesis hZ : is_inner_convex Z.
Hypothesis hKZ : forall x, K x -> Z (psi x).
Hypothesis halpha0 : forall p, 0 <= alpha p.
Hypothesis halpha : forall p z, (2 <= p <= n)%N -> Z z ->
  ZNG p (J V G p z) <= alpha p.
Hypothesis hH2 :
  is_holder_bound (K : set T) ((fun x => (psi x).2) : T -> TH) delta H2.

(** Source for [ho_homog_family_size]: MK2 thm:ho (homog), proof,
    l. 3060, with Federer 5.2.15, p. 556: on K the map F p w, p >= 2,
    is bounded by alpha_p and has the Hölder bound alpha_(p+1) H. *)
Lemma ho_homog_family_size (p : nat) (w : seq 'I_NI) :
  (2 <= p)%N -> (p < n)%N ->
  ho_size_bound hS K t delta (family p w)
    (alpha p + real_power t delta * (alpha p.+1 * H2)).
Proof.
move=> hp2 hp.
have hH0 : 0 <= H2 := hH2.1.
have hbound (u : ZG p) : `|evG p (args p w) u| <= ZNG p u.
  have hB := multilinear_operator_bound
    (continuous_multilinear_norm_laws (hZG p) u) (args p w).
  apply: le_trans hB _; rewrite -[X in _ <= X]mulr1.
  apply: ler_wpM2l; last first.
    exact: ho_jet_arguments_prod (@ho_lift_coordinate_norm R m k) p w.
  exact: (real_seminorm_nonnegative
    (continuous_multilinear_norm_is_norm GS (hZG p)).1 u).
have hpn : (2 <= p <= n)%N by rewrite hp2 ltnW.
have hpn' : (2 <= p.+1 <= n)%N by rewrite hp (leq_trans hp2).
exists (alpha p), (alpha p.+1 * H2); split=> //; split; last split=> //.
  move=> x hx; rewrite scalar_inner_normE /ho_jet_family.
  apply: le_trans (hbound _) _.
  exact: halpha hpn (hKZ hx).
split; first by rewrite mulr_ge0.
move=> x y hx hy; rewrite !inner_metric_distanceE scalar_inner_normE.
rewrite /ho_jet_family.
have hL := ho_homog_jet_lipschitz hG hcyl (args p w) hp hZV hZ (halpha0 _)
  (fun z hz => halpha hpn' hz) (hKZ hx) (hKZ hy).
apply: le_trans hL _; rewrite -!mulrA; apply: ler_wpM2l=> //.
have hpr := ho_jet_arguments_prod (@ho_lift_coordinate_norm R m k) p w.
have hpr0 : 0 <= \prod_(l < p) NP (args p w l).
  by apply: prodr_ge0=> l _; exact: inner_norm_nonnegative.
have := hH2.2 x y hx hy; rewrite inner_metric_distanceE=> hxy.
apply: le_trans (ler_wpM2r (inner_norm_nonnegative _ _) hpr) _.
by rewrite mul1r.
Qed.

Hypothesis ht : 0 < t.
Hypothesis hKU : K `<=` U.
Hypothesis hU : forall y, U y -> norm_domain_interior NX U y.
Variables (J0 : nat) (Bd : R).
Hypothesis hB0 : 0 <= Bd.
Hypothesis hDd : forall i : 'I_m,
  ho_order_bound hP U K t delta J0 (fun x => d i x) (Bd / t).

Local Notation S :=
  (fun p => alpha p + real_power t delta * (alpha p.+1 * H2)).

(** Source for [ho_homog_chain_partials]: MK2 thm:ho (homog), proof,
    ll. 3060–3070, with Federer 3.1.11, pp. 219–223: the chain
    estimate of [ho_order_bound_chain_partials] for F p w, p >= 2,
    with order bounds of the d_i in place of those of D_i psi. *)
Theorem ho_homog_chain_partials (j p : nat) (w : seq 'I_NI) :
  (2 <= p)%N -> (j <= J0.+1)%N -> (j + p < n)%N ->
  ho_order_bound hS U K t delta j (family p w)
    (ho_chain_bound S NI Bd j p).
Proof.
have hS0 p' : (p' <= n.-1)%N -> 0 <= S p'.
  move=> _; apply: addr_ge0=> //; apply: mulr_ge0.
    exact: real_power_nonnegative.
  by apply: mulr_ge0=> //; exact: hH2.1.
elim: j p w=> [|j ih] p w hp2 hjJ hjp.
  have hp : (p < n)%N by rewrite add0n in hjp.
  split; first exact: ho_homog_family_size.
  apply: (ho_jet_family_class b hG hpsi hUV w)=> //.
  by rewrite addn0; exact: ltnW.
have hp : (p < n)%N by apply: leq_ltn_trans hjp; rewrite leq_addl.
have hjp' : (j + p.+1 < n)%N by rewrite addnS -addSn.
have hC0 : 0 <= ho_chain_bound S NI Bd j p.+1.
  apply: (@ho_chain_bound_nonneg _ _ _ _ n.-1)=> //.
  by rewrite -ltnS prednK // (leq_ltn_trans (leq0n _) hjp').
split.
  apply: ho_size_bound_le (ho_homog_family_size w hp2 hp) _.
  by rewrite lerDl !mulr_ge0 // exprn_ge0.
split.
  by apply: (ho_jet_family_class b hG hpsi hUV w)=> //; rewrite addn1.
move=> i.
have hjJ' : (j <= J0)%N by rewrite -ltnS.
have hDij := ho_order_bound_lower_le hjJ' (hDd i).
have hcD l : ho_order_bound hS U K t delta j
    (fun x => c l (d i x)) (1 * (Bd / t)).
  apply: ho_order_bound_hom ht hKU ler01 _ hDij=> z.
  by rewrite mul1r; exact: ho_lift_functional_norm.
have hterm l : ho_order_bound hS U K t delta j
    (fun x => c l (d i x) *: family p.+1 (rcons w l) x)
    (2 ^+ j * (1 * (Bd / t)) * ho_chain_bound S NI Bd j p.+1).
  exact: ho_order_bound_product ht hKU hU (hcD l)
    (ih _ _ (leq_trans hp2 (leqnSn p)) (ltnW hjJ) hjp').
have hsum := ho_order_bound_sum (index_enum 'I_NI) ht hKU hU hterm.
apply: ho_order_bound_agree hKU _ (ho_order_bound_le ht hsum _).
  by move=> x hx; rewrite ho_homog_family_partial.
rewrite big_const_ord iter_addr_0.
rewrite -[_ *+ NI]mulr_natl.
have -> : NI%:R * (2 ^+ j * (1 * (Bd / t)) *
    ho_chain_bound S NI Bd j p.+1) =
  NI%:R * 2 ^+ j * Bd * ho_chain_bound S NI Bd j p.+1 / t.
  by field; rewrite gt_eqF.
apply: ler_wpM2r; first by rewrite invr_ge0 ltW.
by rewrite lerDr hS0 // -ltnS prednK // (leq_ltn_trans (leq0n _) hp).
Qed.

(** Source for [ho_homog_family_order_bound]: MK2 thm:ho (homog),
    proof, l. 3070, cf. eq:ho:AO, l. 3020: F p w, p >= 2, has the
    order-j bound Smax (1 + N 2^j B)^j, where Smax bounds
    alpha_p' + t^delta alpha_(p'+1) H for 2 <= p' < n. *)
Theorem ho_homog_family_order_bound (Smax : R) (j p : nat)
    (w : seq 'I_NI) :
  (forall p', (2 <= p')%N -> (p' < n)%N -> S p' <= Smax) -> 0 <= Smax ->
  (2 <= p)%N -> (j <= J0.+1)%N -> (j + p < n)%N ->
  ho_order_bound hS U K t delta j (family p w)
    (Smax * (1 + NI%:R * 2 ^+ j * Bd) ^+ j).
Proof.
move=> hSm hSm0 hp2 hjJ hjp.
have hn : (0 < n)%N := leq_ltn_trans (leq0n _) hjp.
apply: ho_order_bound_le ht (ho_homog_chain_partials w hp2 hjJ hjp) _.
rewrite (ho_homog_chain_shift _ _ _ _ hp2).
apply: (@ho_chain_bound_closed_le _ _ _ _ _ n.-1)=> //; last first.
  by rewrite -ltnS prednK.
move=> p' hp'; case: ifP=> h2; first by rewrite lexx.
have hp'n : (p' < n)%N by rewrite -(prednK hn) ltnS.
rewrite hSm ?andbT //; last by rewrite leqNgt h2.
apply: addr_ge0=> //; apply: mulr_ge0; first exact: real_power_nonnegative.
by apply: mulr_ge0=> //; exact: hH2.1.
Qed.
End HoHomogChain.

Section HoHomogEntries.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation hXY := (product_inner_productP hX hY).
Local Notation hP := (product_inner_productP hXY hH).
Local Notation P := ((X * Y) * H)%type.
Local Notation NP := (inner_norm hP).
Local Notation GP := (inner_norm_real_norm hP).
Local Notation D := (@current_map_differential R m k).
Local Notation e := (@coordinate_basis R m).
Local Notation ey := (@coordinate_basis R k).
Local Notation DY := (regularity_partial hY).
Local Notation DP := (regularity_partial hP).
Local Notation hS := (scalar_inner_productP R).
Local Notation T := (inner_metric_space hX).
Local Notation TH := (inner_metric_space hH).
Local Notation NS := (fun t : R^o => `|t|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation ZG :=
  (fun j => @ContinuousMultilinear.space R j P R^o NP NS GP GS).
Local Notation evG :=
  (fun j => @ContinuousMultilinear.evaluation R j P R^o NP NS GP GS).
Local Notation ZNG :=
  (fun j => @ContinuousMultilinear.norm R j P R^o NP NS GP GS).
Local Notation hZG :=
  (fun j => @ContinuousMultilinear.laws R j P R^o NP NS GP GS).
Local Notation J V G j := (@PartialFunctionExtension.value P (ZG j)
  (@norm_higher_differential R P R^o NP NS GP GS ZG evG ZNG hZG V G j) 0).
Local Notation IP := ((('I_m + 'I_k) + ('I_m * 'I_k))%type).
Local Notation NI := #|{: IP}|.
Local Notation b := (@ho_lift_coordinate R m k).
Local Notation c := (@ho_lift_functional R m k).
Local Notation I := ('I_m * 'I_k)%type.
Local Notation E := (fun q : I => euclidean_rank_one_hom (e q.1) (ey q.2)).
Local Notation second := (@regularity_second R m k).

Variables (U K : set X) (t delta : R).
Hypothesis ht : 0 < t.
Hypothesis hKU : K `<=` U.
Hypothesis hU : forall y, U y -> norm_domain_interior NX U y.
Variables (f : X -> Y) (J0 : nat) (Bf : R).
Local Notation psi := (regularity_lift U f).
Hypothesis hf : norm_class GX GY U f J0.+2.
Hypothesis hfB : forall s : seq 'I_m, (1 <= size s <= J0.+2)%N ->
  ho_size_bound hY K t delta (DY U f s) (Bf / t ^+ (size s).-1).

(** Source for [ho_homog_lift_direction_bound]: MK2 thm:ho, proof,
    eq:ho:psi-bound, with Federer 3.1.11, p. 223, and 5.2.11,
    p. 547: the H component D D_i f of D_i psi has the order-J bound
    m B_f / t. *)
Lemma ho_homog_lift_direction_bound (i : 'I_m) :
  ho_order_bound hP U K t delta J0
    (fun x => (((0, 0), (DP U psi [:: i] x).2) : P)) (m%:R * Bf / t).
Proof.
have hg := ho_lift_partial_component hKU hf hfB i.
have h3 : ho_order_bound hP U K t delta J0
    (fun x => @product_second_injection_hom R (X * Y)%type H
      (D U (DY U f [:: i]) x)) (1 * (m%:R * (Bf / t))).
  have := @ho_order_bound_hom R m U K t delta _ _ _ _ hH hP
    (@product_second_injection_hom R (X * Y)%type H) 1 J0 _
    (m%:R * (Bf / t)) ht hKU ler01.
  apply=> [w|]; first by rewrite product_second_injection_norm mul1r.
  apply: ho_order_bound_differential=> //.
    exact: (@regularity_partial_seq_class R m Y _ hY U f [:: i] 1
      (norm_class_lower (isT : (2 <= J0.+2)%N) hf)).
  by move=> l; exact: ho_order_bound_partial hg.
rewrite mul1r mulrA in h3; apply: (ho_order_bound_agree hKU _ h3)=> x hx.
by rewrite (ho_lift_partial_value hU hf i hx).
Qed.

Variables (V : set P) (G : P -> R^o) (n : nat).
Hypothesis hG : norm_class GP GS V G n.
Hypothesis hcyl : forall z1 z2 : P, V z1 -> V z2 -> z1.2 = z2.2 ->
  G z1 = G z2.
Hypothesis hUV : forall x, U x -> V (psi x).
Variables (Z : set P) (H2 : R) (alpha : nat -> R).
Hypothesis hZV : Z `<=` V.
Hypothesis hZ : is_inner_convex Z.
Hypothesis hKZ : forall x, K x -> Z (psi x).
Hypothesis halpha0 : forall p, 0 <= alpha p.
Hypothesis halpha : forall p z, (2 <= p <= n)%N -> Z z ->
  ZNG p (J V G p z) <= alpha p.
Hypothesis hH2 :
  is_holder_bound (K : set T) ((fun x => (psi x).2) : T -> TH) delta H2.
Hypothesis hBf0 : 0 <= Bf.
Variable Smax : R.
Hypothesis hSm : forall p', (2 <= p')%N -> (p' < n)%N ->
  alpha p' + real_power t delta * (alpha p'.+1 * H2) <= Smax.
Hypothesis hSm0 : 0 <= Smax.
Local Notation OB hC := (fun j u B => ho_order_bound hC U K t delta j u B).

(** Source for [ho_homog_value_bound]: MK2 thm:ho (homog), proof,
    l. 3070: the order-j bound Smax (1 + N 2^j m B_f)^j of the maps
    F 2 w. *)
Definition ho_homog_value_bound (j : nat) : R :=
  Smax * (1 + NI%:R * 2 ^+ j * (m%:R * Bf)) ^+ j.

(** Source for [ho_homog_second_order_bound]: MK2 thm:ho (homog),
    proof, l. 3070, cf. eq:ho:AO, l. 3020: for |w1|, |w2| <= 1,
    x |-> <w1 w2, D^2 G(psi x)> has the order-j bound N^2 B_j. *)
Lemma ho_homog_second_order_bound (j : nat) (w1 w2 : P) :
  NP w1 <= 1 -> NP w2 <= 1 -> (j <= J0.+1)%N -> (j.+2 < n)%N ->
  OB hS j (fun x => (second V G w1 w2 (psi x) : R^o))
    (NI%:R * (NI%:R * ho_homog_value_bound j)).
Proof.
move=> hw1 hw2 hjJ hjn.
have hjp : (j + 2 < n)%N by rewrite addn2.
have hf2 : norm_class GX GY U f 2.
  by apply: norm_class_lower hf; rewrite !ltnS.
have hpsi : norm_class GX GP U psi 1 := regularity_lift_class hU hf2.
have hmB : 0 <= m%:R * Bf by rewrite mulr_ge0 ?ler0n.
have hfam (w : seq 'I_NI) : OB hS j (ho_jet_family hP b V G psi 2 w)
    (ho_homog_value_bound j).
  have hDd (i : 'I_m) : ho_order_bound hP U K t delta J0
      (fun x => (((0, 0), (DP U psi [:: i] x).2) : P)) (m%:R * Bf / t).
    exact: ho_homog_lift_direction_bound.
  exact: (ho_homog_family_order_bound hG hcyl hpsi hUV hZV hZ hKZ halpha0
    halpha hH2 ht hKU hU hmB hDd w hSm hSm0 (isT : (2 <= 2)%N) hjJ hjp).
have e1 : (fun x => (second V G w1 w2 (psi x) : R^o)) =
    (fun x => \sum_(l1 < NI) c l1 w1 *:
      \sum_(l2 < NI) c l2 w2 *:
        (ho_jet_family hP b V G psi 2 [:: l1; l2] x : R^o)).
  apply: funext=> x; rewrite ho_second_expand; apply: eq_bigr=> l1 _.
  rewrite /GRing.scale /= big_distrr /=; apply: eq_bigr=> l2 _.
  by rewrite ho_second_family.
rewrite e1.
have hB0 : 0 <= ho_homog_value_bound j.
  by rewrite /ho_homog_value_bound mulr_ge0 // exprn_ge0 // addr_ge0
    // !mulr_ge0 ?ler0n ?exprn_ge0.
have hin l1 : OB hS j (fun x => \sum_(l2 < NI) c l2 w2 *:
    (ho_jet_family hP b V G psi 2 [:: l1; l2] x : R^o))
    (NI%:R * ho_homog_value_bound j).
  have hs := @ho_order_bound_sum R m R^o _ hS U K t delta 'I_NI j
    (index_enum 'I_NI) (fun l2 x => c l2 w2 *:
      (ho_jet_family hP b V G psi 2 [:: l1; l2] x : R^o))
    (fun l2 => `|c l2 w2| * ho_homog_value_bound j) ht hKU hU
    (fun l2 => ho_order_bound_scale (c l2 w2) ht hKU (hfam [:: l1; l2])).
  apply: ho_order_bound_le ht hs _.
  apply: ho_sum_abs_bound=> // l; exact: ho_coordinate_abs.
have hs := @ho_order_bound_sum R m R^o _ hS U K t delta 'I_NI j
  (index_enum 'I_NI) (fun l1 x => c l1 w1 *: \sum_(l2 < NI) c l2 w2 *:
    (ho_jet_family hP b V G psi 2 [:: l1; l2] x : R^o))
  (fun l1 => `|c l1 w1| * (NI%:R * ho_homog_value_bound j)) ht hKU hU
  (fun l1 => ho_order_bound_scale (c l1 w1) ht hKU (hin l1)).
apply: ho_order_bound_le ht hs _.
have hN0 : 0 <= NI%:R * ho_homog_value_bound j by rewrite mulr_ge0.
apply: ho_sum_abs_bound=> // l; exact: ho_coordinate_abs.
Qed.

(** Source for [ho_homog_entry_order_bound]: MK2 thm:ho (homog),
    proof, l. 3070, cf. eq:ho:AO, l. 3020, with Federer 5.2.15(5),
    p. 554: the entries y |-> <E_r o E_r', A(y)> have the order-j
    bound N^2 B_j. *)
Lemma ho_homog_entry_order_bound (A : X -> S_m H R^o 2) (j : nat)
    (r r' : I) :
  (forall x, U x -> forall sigma tau : H,
    A x [tuple sigma; tau] =
      second V G ((0, 0), sigma) ((0, 0), tau) (psi x)) ->
  (j <= J0.+1)%N -> (j.+2 < n)%N ->
  OB hS j (fun y => (A y [tuple E r; E r'] : R^o))
    (NI%:R * (NI%:R * ho_homog_value_bound j)).
Proof.
move=> h5 hjJ hjn.
have hE q : NP ((0, 0), E q) <= 1.
  rewrite (product_second_injection_norm hXY hH).
  by rewrite (@ho_rank_one_basis_norm R m k).
have hb := ho_homog_second_order_bound (hE r) (hE r') hjJ hjn.
apply: (ho_order_bound_agree hKU _ hb)=> x hx.
by rewrite h5.
Qed.
End HoHomogEntries.
