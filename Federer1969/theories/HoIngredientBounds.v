(** MK2.tex, thm:ho, proof, ll. 2985–3020 (eq:ho:H-vs-E, l. 2858;
    eq:ho:psi-bound and eq:ho:AO), with Federer (1969), 3.1.11,
    pp. 219–223, and 5.2.15(5), (9), p. 554: explicit order bounds of
    the ingredients of the step of thm:ho, consumed by
    [ho_omega_order_bound] (HoOmegaBound.v).

    - [ho_ingredient_lin_sum]: a linear functional commutes with finite
      linear combinations (Federer 1.1.1, p. 8);
    - [ho_first_expand], [ho_second_expand]: <w, DG(z)> and
      <w1 w2, D^2 G(z)> expanded in the orthonormal coordinate family
      b_l of P (Federer 3.1.11, p. 219, multilinearity);
    - [ho_first_family], [ho_second_family]: the coordinate values are
      the maps [ho_jet_family] of HoOrderJet.v for words of length 1
      and 2;
    - [ho_jet_value_bound]: the bound
      B_j = S_max (1 + N 2^j (t + t B_f + m B_f))^j of
      [ho_lift_jet_order_bound], N = m + k + m k;
    - [ho_first_order_bound], [ho_second_order_bound]: order-j bounds
      N B_j and N^2 B_j of x |-> <w, DG(psi x)> and
      x |-> <w1 w2, D^2 G(psi x)> for |w|, |w1|, |w2| <= 1;
    - [ho_entry_order_bound] (B_A): the entries
      y |-> <E_r o E_r', A(y)> have the order-j bound N^2 B_j;
    - [ho_omega_first_order_bound] (B_1): Omega_(i) of Federer
      5.2.15(9) has the order-j bound
      m k (N B_j + N^2 B_j (1 + k 2^j B_f));
    - [ho_lift_holder_bound] (H_psi, MK2 eq:ho:H-vs-E): on a set K of
      diameter at most d, with a Lipschitz bound L of f and a Hölder
      bound h of Df, psi has the Hölder bound d^(1-delta) (1 + L) + h;
      [ho_lift_holder_ball]: on a ball B(b, rho) in U, the bound
      (2 rho)^(1-delta) (1 + |Df(b)| + h rho^delta) + h. *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp
  classical_sets constructive_ereal ereal topology lra ring.
From Federer Require Import Hom Bilinear TensorUP GrassmannAbbreviations
  FiniteCoordinates FieldCoordinateFunctional EuclideanInnerProduct
  EuclideanHomInnerCharts CoordinateProjection EuclideanRankOneInner
  EuclideanCoordinateTopology EuclideanCoordinateMetric InnerProductUP
  InnerNorm InnerNormInequalities InnerMetric InnerConvex
  HilbertFormCompactness ProductInner ProductInnerPairRegularity
  ScalarInnerProduct RealNormUP NormDifferentialUP NormRegularity
  ContinuousMultilinearSealed PartialFunctionUP PartialFunctionExtensionSealed
  RealPower RealPowerSuccessor HolderConstant CurrentMapDifferential
  CoveringFamilyUP RegularitySetup
  SymmetricForms RegularityStatement RegularityJetPartials RegularityQ2Data
  RegularityOmega NormHigherDifferential SphereIntegralParametric
  HoOrderBound HoOrderJet HoOrderLift HoOmegaBound HoJetPartials
  RegularityHomColumns.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [ho_ingredient_lin_sum]: Federer 1.1.1, p. 8: a linear
    real functional commutes with finite linear combinations. *)
Lemma ho_ingredient_lin_sum (R : realType) (W : lmodType R) (F : W -> R^o)
    (hF : linear F) n (a : 'I_n -> R) (v : 'I_n -> W) :
  F (\sum_(j < n) a j *: v j) = \sum_(j < n) a j * F (v j).
Proof.
elim: n a v=> [|n IH] a v; first by rewrite !big_ord0 (lin0 hF).
by rewrite !big_ord_recr /= (linD hF) (linZ hF) IH.
Qed.

(** Source for [ho_sum_abs_bound]: the elementary estimate
    sum_l |a_l| B <= n B for |a_l| <= 1 and B >= 0. *)
Lemma ho_sum_abs_bound (R : realType) n (a : 'I_n -> R) (B : R) :
  0 <= B -> (forall l, `|a l| <= 1) ->
  \sum_(l < n) `|a l| * B <= n%:R * B.
Proof.
move=> hB ha; apply: (@le_trans _ _ (\sum_(l < n) B)).
  by apply: ler_sum=> l _; rewrite -[X in _ <= X]mul1r ler_wpM2r.
by rewrite sumr_const card_ord mulr_natl.
Qed.

Section HoIngredientBounds.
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
Local Notation e := (@coordinate_basis R m).
Local Notation ey := (@coordinate_basis R k).
Local Notation DY := (regularity_partial hY).
Local Notation hS := (scalar_inner_productP R).
Local Notation T := (inner_metric_space hX).
Local Notation TP := (inner_metric_space hP).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation I := ('I_m * 'I_k)%type.
Local Notation E := (fun q : I => euclidean_rank_one_hom (e q.1) (ey q.2)).
Local Notation Pc j := (@field_coordinate_functional R k j).
Local Notation IP := ((('I_m + 'I_k) + ('I_m * 'I_k))%type).
Local Notation NI := #|{: IP}|.
Local Notation b := (@ho_lift_coordinate R m k).
Local Notation c := (@ho_lift_functional R m k).
Local Notation first := (@regularity_first R m k).
Local Notation second := (@regularity_second R m k).
Local Notation NN := ((m + k + m * k)%:R : R).

(** Source for [ho_coordinate_abs]: Federer 1.7.9, p. 35: the
    coordinates of a vector of length at most 1 are at most 1. *)
Lemma ho_coordinate_abs (l : 'I_NI) (w : P) : NP w <= 1 -> `|c l w| <= 1.
Proof.
move=> hw; apply: le_trans hw.
by have := ho_lift_functional_norm l w; rewrite scalar_inner_normE.
Qed.

Variables (V : set P) (G : P -> R^o).

(** Source for [ho_first_expand]: Federer 3.1.11, p. 219, and 1.1.1,
    p. 8: <w, DG(z)> = sum_l c_l(w) <b_l, DG(z)>. *)
Lemma ho_first_expand (w z : P) :
  first V G w z = \sum_(l < NI) c l w * first V G (b l) z.
Proof.
rewrite [in LHS](ho_lift_coordinate_span w).
exact: (ho_ingredient_lin_sum (regularity_first_linear V G z)).
Qed.

(** Source for [ho_second_expand]: Federer 3.1.11, p. 219, and 1.1.1,
    p. 8: <w1 w2, D^2 G(z)> = sum_(l1, l2) c_l1(w1) c_l2(w2)
    <b_l1 b_l2, D^2 G(z)>. *)
Lemma ho_second_expand (w1 w2 z : P) :
  second V G w1 w2 z =
    \sum_(l1 < NI) \sum_(l2 < NI)
      c l1 w1 * (c l2 w2 * second V G (b l1) (b l2) z).
Proof.
have [h1 h2] := regularity_second_bilinear V G z.
rewrite [in LHS](ho_lift_coordinate_span w1).
rewrite (ho_ingredient_lin_sum (h1 w2)).
apply: eq_bigr=> l1 _; rewrite -big_distrr /=; congr (_ * _).
rewrite [in LHS](ho_lift_coordinate_span w2).
exact: (ho_ingredient_lin_sum (h2 (b l1))).
Qed.

Variables (U : set X) (f : X -> Y).
Local Notation psi := (regularity_lift U f).
Local Notation family := (ho_jet_family hP b V G psi).

(** Source for [ho_first_family]: MK2 thm:ho, proof, l. 3010: the
    coordinate value <b_l, DG(psi x)> is [ho_jet_family] at the word
    (l). *)
Lemma ho_first_family (l : 'I_NI) (x : X) :
  first V G (b l) (psi x) = family 1 [:: l] x.
Proof.
rewrite /regularity_first /ho_jet_family /regularity_integrand_jet.
have -> : [ffun j => tnth [tuple b l] j] = ho_jet_arguments b 1 [:: l].
  by apply/ffunP=> j; rewrite (ord1 j) !ffunE.
by [].
Qed.

(** Source for [ho_second_family]: MK2 thm:ho, proof, l. 3010: the
    coordinate value <b_l1 b_l2, D^2 G(psi x)> is [ho_jet_family] at
    the word (l1, l2). *)
Lemma ho_second_family (l1 l2 : 'I_NI) (x : X) :
  second V G (b l1) (b l2) (psi x) = family 2 [:: l1; l2] x.
Proof.
rewrite /regularity_second /ho_jet_family /regularity_integrand_jet.
have -> : [ffun j => tnth [tuple b l1; b l2] j] =
    ho_jet_arguments b 2 [:: l1; l2].
  by apply/ffunP=> -[[|[|j]] hj] //; rewrite !ffunE.
by [].
Qed.

Variables (K : set X) (t delta : R).
Hypothesis ht : 0 < t.
Hypothesis hKU : K `<=` U.
Hypothesis hU : forall y, U y -> norm_domain_interior NX U y.
Variables (J0 : nat) (Bf : R).
Hypothesis hf : norm_class GX GY U f J0.+2.
Hypothesis hfB : forall s : seq 'I_m, (1 <= size s <= J0.+2)%N ->
  ho_size_bound hY K t delta (DY U f s) (Bf / t ^+ (size s).-1).
Variable n : nat.
Hypothesis hG : norm_class GP GS V G n.
Hypothesis hUV : forall x, U x -> V (psi x).
Variables (Z : set P) (Hpsi : R) (alpha : nat -> R).
Hypothesis hZV : Z `<=` V.
Hypothesis hZ : is_inner_convex Z.
Hypothesis hKZ : forall x, K x -> Z (psi x).
Hypothesis halpha0 : forall p, 0 <= alpha p.
Hypothesis halpha : forall p z, (p <= n)%N -> Z z ->
  @ContinuousMultilinear.norm R p P R^o NP (fun t : R^o => `|t|) GP GS
    (@PartialFunctionExtension.value P
      (@ContinuousMultilinear.space R p P R^o NP (fun t : R^o => `|t|) GP GS)
      (@norm_higher_differential R P R^o NP (fun t : R^o => `|t|) GP GS
        (fun j => @ContinuousMultilinear.space R j P R^o NP
          (fun t : R^o => `|t|) GP GS)
        (fun j => @ContinuousMultilinear.evaluation R j P R^o NP
          (fun t : R^o => `|t|) GP GS)
        (fun j => @ContinuousMultilinear.norm R j P R^o NP
          (fun t : R^o => `|t|) GP GS)
        (fun j => @ContinuousMultilinear.laws R j P R^o NP
          (fun t : R^o => `|t|) GP GS) V G p) 0 z) <= alpha p.
Hypothesis hHpsi : is_holder_bound (K : set T) (psi : T -> TP) delta Hpsi.
Hypothesis hBf0 : 0 <= Bf.
Variable Smax : R.
Hypothesis hSm : forall p', (p' < n)%N ->
  alpha p' + real_power t delta * (alpha p'.+1 * Hpsi) <= Smax.

Local Notation OB hC := (fun j u B => ho_order_bound hC U K t delta j u B).

(** Source for [ho_jet_value_bound]: MK2 thm:ho, proof, l. 3020: the
    order-j bound S_max (1 + N 2^j (t + t B_f + m B_f))^j of
    [ho_lift_jet_order_bound]. *)
Definition ho_jet_value_bound (j : nat) : R :=
  Smax * (1 + NN * 2 ^+ j * (t + t * Bf + m%:R * Bf)) ^+ j.

(** Source for [ho_family_order_bound]: MK2 thm:ho, proof, l. 3020:
    the coordinate values have the order-j bound B_j. *)
Lemma ho_family_order_bound (j p : nat) (w : seq 'I_NI) :
  (j <= J0.+1)%N -> (j + p < n)%N ->
  OB hS j (family p w) (ho_jet_value_bound j).
Proof.
move=> hjJ hjp.
exact: (ho_lift_jet_order_bound ht hKU hU hf hfB hG hUV hZV hZ hKZ halpha0
  halpha hHpsi hBf0 w hSm hjJ hjp).
Qed.

(** Source for [ho_first_order_bound]: MK2 thm:ho, proof, eq:ho:AO,
    l. 3020: for |w| <= 1, x |-> <w, DG(psi x)> has the order-j bound
    N B_j. *)
Lemma ho_first_order_bound (j : nat) (w : P) :
  NP w <= 1 -> (j <= J0.+1)%N -> (j.+1 < n)%N ->
  OB hS j (fun x => (first V G w (psi x) : R^o))
    (NI%:R * ho_jet_value_bound j).
Proof.
move=> hw hjJ hjn.
have hjp : (j + 1 < n)%N by rewrite addn1.
have e1 : (fun x => (first V G w (psi x) : R^o)) =
    (fun x => \sum_(l < NI) c l w *: (family 1 [:: l] x : R^o)).
  apply: funext=> x; rewrite ho_first_expand; apply: eq_bigr=> l _.
  by rewrite ho_first_family.
rewrite e1.
have hs := @ho_order_bound_sum R m R^o _ hS U K t delta 'I_NI j
  (index_enum 'I_NI) (fun l x => c l w *: (family 1 [:: l] x : R^o))
  (fun l => `|c l w| * ho_jet_value_bound j) ht hKU hU
  (fun l => ho_order_bound_scale (c l w) ht hKU
    (ho_family_order_bound [:: l] hjJ hjp)).
apply: ho_order_bound_le ht hs _.
have hB0 : 0 <= ho_jet_value_bound j.
  exact: ho_order_bound_ge0 (ho_family_order_bound [::] hjJ hjp).
apply: ho_sum_abs_bound=> // l; exact: ho_coordinate_abs.
Qed.

(** Source for [ho_second_order_bound]: MK2 thm:ho, proof, eq:ho:AO,
    l. 3020: for |w1|, |w2| <= 1, x |-> <w1 w2, D^2 G(psi x)> has the
    order-j bound N^2 B_j. *)
Lemma ho_second_order_bound (j : nat) (w1 w2 : P) :
  NP w1 <= 1 -> NP w2 <= 1 -> (j <= J0.+1)%N -> (j.+2 < n)%N ->
  OB hS j (fun x => (second V G w1 w2 (psi x) : R^o))
    (NI%:R * (NI%:R * ho_jet_value_bound j)).
Proof.
move=> hw1 hw2 hjJ hjn.
have hjp : (j + 2 < n)%N by rewrite addn2.
have e1 : (fun x => (second V G w1 w2 (psi x) : R^o)) =
    (fun x => \sum_(l1 < NI) c l1 w1 *:
      \sum_(l2 < NI) c l2 w2 *: (family 2 [:: l1; l2] x : R^o)).
  apply: funext=> x; rewrite ho_second_expand; apply: eq_bigr=> l1 _.
  rewrite /GRing.scale /= big_distrr /=; apply: eq_bigr=> l2 _.
  by rewrite ho_second_family.
rewrite e1.
have hB0 : 0 <= ho_jet_value_bound j.
  exact: ho_order_bound_ge0 (ho_family_order_bound [::] hjJ hjp).
have hin l1 : OB hS j (fun x => \sum_(l2 < NI) c l2 w2 *:
    (family 2 [:: l1; l2] x : R^o)) (NI%:R * ho_jet_value_bound j).
  have hs := @ho_order_bound_sum R m R^o _ hS U K t delta 'I_NI j
    (index_enum 'I_NI) (fun l2 x => c l2 w2 *: (family 2 [:: l1; l2] x : R^o))
    (fun l2 => `|c l2 w2| * ho_jet_value_bound j) ht hKU hU
    (fun l2 => ho_order_bound_scale (c l2 w2) ht hKU
      (ho_family_order_bound [:: l1; l2] hjJ hjp)).
  apply: ho_order_bound_le ht hs _.
  apply: ho_sum_abs_bound=> // l; exact: ho_coordinate_abs.
have hs := @ho_order_bound_sum R m R^o _ hS U K t delta 'I_NI j
  (index_enum 'I_NI) (fun l1 x => c l1 w1 *: \sum_(l2 < NI) c l2 w2 *:
    (family 2 [:: l1; l2] x : R^o))
  (fun l1 => `|c l1 w1| * (NI%:R * ho_jet_value_bound j)) ht hKU hU
  (fun l1 => ho_order_bound_scale (c l1 w1) ht hKU (hin l1)).
apply: ho_order_bound_le ht hs _.
have hN0 : 0 <= NI%:R * ho_jet_value_bound j by rewrite mulr_ge0.
apply: ho_sum_abs_bound=> // l; exact: ho_coordinate_abs.
Qed.

(** Source for [ho_hom_slot_norm]: Federer 1.7.11, p. 36: the vector
    ((0, 0), s) of P has the length of s. *)
Lemma ho_hom_slot_norm (s : H) : NP ((0, 0), s) = NH s.
Proof. exact: (product_second_injection_norm hXY hH s). Qed.

(** Source for [ho_entry_order_bound]: MK2 thm:ho, proof, eq:ho:AO,
    l. 3020, with Federer 5.2.15(5), p. 554: the entries
    y |-> <E_r o E_r', A(y)> have the order-j bound N^2 B_j. *)
Lemma ho_entry_order_bound (A : X -> S_m H R^o 2) (j : nat) (r r' : I) :
  (forall x, U x -> forall sigma tau : H,
    A x [tuple sigma; tau] =
      second V G ((0, 0), sigma) ((0, 0), tau) (psi x)) ->
  (j <= J0.+1)%N -> (j.+2 < n)%N ->
  OB hS j (fun y => (A y [tuple E r; E r'] : R^o))
    (NI%:R * (NI%:R * ho_jet_value_bound j)).
Proof.
move=> h5 hjJ hjn.
have hE q : NP ((0, 0), E q) <= 1.
  by rewrite ho_hom_slot_norm (@ho_rank_one_basis_norm R m k).
have hb := ho_second_order_bound (hE r) (hE r') hjJ hjn.
apply: (ho_order_bound_agree hKU _ hb)=> x hx.
by rewrite h5.
Qed.

(** Source for [ho_value_slot_hom]: Federer 1.7.11, p. 36: the
    injection y |-> ((0, y), 0) of R^(n-m) into P. *)
Definition ho_value_slot_hom : Hom Y P :=
  hom_comp (@product_first_injection_hom R [the lmodType R of (X * Y)%type] H)
    (@product_second_injection_hom R X Y).

(** Source for [ho_value_slot_homE]: the value of [ho_value_slot_hom]. *)
Lemma ho_value_slot_homE (y : Y) : ho_value_slot_hom y = ((0, y), 0).
Proof. by []. Qed.

(** Source for [ho_value_slot_linear]: Federer 3.1.11, p. 219: the
    map y |-> <w1 ((0, y), 0), D^2 G(z)> is linear. *)
Lemma ho_value_slot_linear (w1 z : P) :
  linear (fun y : Y => (second V G w1 ((0, y), 0) z : R^o)).
Proof.
have [_ h2] := regularity_second_bilinear V G z.
move=> a u v /=.
rewrite -!ho_value_slot_homE (hom_linear ho_value_slot_hom a u v).
exact: (h2 w1).
Qed.

(** Source for [ho_direction_expand]: Federer 3.1.11, p. 219, with
    the coordinate expansion y = sum_l y_l ey_l:
    <w1 ((a, y), 0), D^2 G(z)> = <w1 ((a, 0), 0), D^2 G(z)> +
    sum_l y_l <w1 ((0, ey_l), 0), D^2 G(z)>. *)
Lemma ho_direction_expand (w1 z : P) (a : X) (y : Y) :
  second V G w1 ((a, y), 0) z =
    second V G w1 ((a, 0), 0) z +
    \sum_(l < k) y l * second V G w1 ((0, ey l), 0) z.
Proof.
have [_ h2] := regularity_second_bilinear V G z.
have -> : ((a, y), 0) = ((a, 0), 0) + ((0, y), 0) :> P.
  rewrite [RHS]/GRing.add /= /add_pair /=; congr (_, _); last by rewrite addr0.
  by rewrite [RHS]/GRing.add /= /add_pair /= addr0 add0r.
rewrite (linD (h2 w1)); congr (_ + _).
rewrite -[in LHS](euclidean_coordinate_expansion y).
exact: (ho_ingredient_lin_sum (ho_value_slot_linear w1 z)).
Qed.
(** Source for [ho_value_slot_norm]: Federer 1.7.11, p. 36: the vector
    ((0, y), 0) of P has the length of y. *)
Lemma ho_value_slot_norm (y : Y) : NP ((0, y), 0) = NY y.
Proof.
rewrite (product_first_injection_norm hXY hH (0, y)).
exact: (product_second_injection_norm hX hY y).
Qed.

(** Source for [ho_point_slot_norm]: Federer 1.7.11, p. 36: the vector
    ((a, 0), 0) of P has the length of a. *)
Lemma ho_point_slot_norm (a : X) : NP ((a, 0), 0) = NX a.
Proof.
rewrite (product_first_injection_norm hXY hH (a, 0)).
exact: (product_first_injection_norm hX hY a).
Qed.

Local Notation TH := (inner_metric_space hH).
Local Notation Df := (@current_map_differential R m k U f).

(** Source for [ho_triple_norm_le]: Federer 1.7.1, p. 28, and 1.7.11,
    p. 36: |((a, y), s)| <= |a| + |y| + |s|. *)
Lemma ho_triple_norm_le (z : P) : NP z <= NX z.1.1 + NY z.1.2 + NH z.2.
Proof.
have hz : z = ((z.1.1, 0), 0) + ((0, z.1.2), 0) + ((0, 0), z.2).
  case: z=> [[a y] s].
  rewrite [RHS]/GRing.add /= /add_pair /= /add_pair /=.
  congr (_, _); last by rewrite !add0r.
  by rewrite addr0 [RHS]/GRing.add /= /add_pair /= addr0 add0r.
rewrite [X in NP X]hz; apply: le_trans (inner_norm_triangle hP _ _) _.
rewrite ho_hom_slot_norm lerD2r.
apply: le_trans (inner_norm_triangle hP _ _) _.
by rewrite ho_point_slot_norm ho_value_slot_norm.
Qed.

(** Source for [ho_power_interpolation]: the elementary estimate
    a <= d^(1 - delta) a^delta for 0 <= a <= d and 0 < delta <= 1,
    used for MK2 eq:ho:H-vs-E, l. 2858. *)
Lemma ho_power_interpolation (a d delta' : R) :
  0 <= a -> a <= d -> 0 < delta' -> delta' <= 1 ->
  a <= real_power d (1 - delta') * real_power a delta'.
Proof.
move=> ha had hd0 hd1.
have [->|ha0] := eqVneq a 0.
  by rewrite mulr_ge0 ?real_power_nonnegative.
have hapos : 0 < a by rewrite lt_neqAle eq_sym ha0 ha.
rewrite -{1}(real_power_one_exponent ha) -{1}[1](subrK delta').
rewrite (real_power_add_exponents_positive _ _ hapos).
rewrite ler_wpM2r ?real_power_nonnegative //.
have [->|hne] := eqVneq delta' 1.
  by rewrite subrr !real_power_zero_exponent.
apply: real_power_monotone=> //.
by rewrite subr_gt0 lt_neqAle hne hd1.
Qed.

(** Source for [ho_lift_holder_bound]: MK2 thm:ho, proof,
    eq:ho:H-vs-E, l. 2858, with Federer 5.2.1, p. 532: if
    |x - y| <= d and |f x - f y| <= L |x - y| for x, y in K, and
    h_delta(Df | K) <= h, then
    h_delta(psi | K) <= d^(1 - delta) (1 + L) + h. *)
Lemma ho_lift_holder_bound (K' : set X) (d L h delta' : R) :
  0 < delta' -> delta' <= 1 -> 0 <= d -> 0 <= L ->
  (forall x y, K' x -> K' y -> NX (x - y) <= d) ->
  (forall x y, K' x -> K' y -> NY (f x - f y) <= L * NX (x - y)) ->
  is_holder_bound (K' : set T) (Df : T -> TH) delta' h ->
  is_holder_bound (K' : set T) (psi : T -> TP) delta'
    (real_power d (1 - delta') * (1 + L) + h).
Proof.
move=> hd0 hd1 hd hL hK hfL [hh hD]; split.
  by rewrite addr_ge0 ?mulr_ge0 ?addr_ge0 ?real_power_nonnegative.
move=> x y hx hy; rewrite !inner_metric_distanceE.
apply: le_trans (ho_triple_norm_le _) _.
have -> : (psi x - psi y).2 = Df x - Df y by [].
have -> : (psi x - psi y).1.2 = f x - f y by [].
have -> : (psi x - psi y).1.1 = x - y by [].
have hx0 := inner_norm_nonnegative hX (x - y).
have hI := ho_power_interpolation hx0 (hK x y hx hy) hd0 hd1.
have hDxy := hD x y hx hy; rewrite !inner_metric_distanceE in hDxy.
have hfxy := le_trans (hfL x y hx hy) (ler_wpM2l hL hI).
apply: le_trans (lerD (lerD hI hfxy) hDxy) _.
by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.

(** Source for [ho_lift_holder_ball]: MK2 thm:ho, proof,
    eq:ho:H-vs-E, l. 2858, with Federer 5.2.15, p. 555: on a ball
    K = B(b, rho) in U, h_delta(psi | K) <=
    (2 rho)^(1 - delta) (1 + |Df(b)| + h rho^delta) + h. *)
Lemma ho_lift_holder_ball (b0 : T) (rho h delta' : R) :
  norm_class GX GY U f 1%N -> metric_open_ball b0 rho `<=` U ->
  0 < delta' -> delta' <= 1 -> 0 <= rho ->
  is_holder_bound (metric_open_ball b0 rho) (Df : T -> TH) delta' h ->
  is_holder_bound (metric_open_ball b0 rho) (psi : T -> TP) delta'
    (real_power (2 * rho) (1 - delta') *
      (1 + (NH (Df b0) + h * real_power rho delta')) + h).
Proof.
move=> hf1 hsub hd0 hd1 hr hD.
have hh : 0 <= h by case: hD.
apply: ho_lift_holder_bound=> //; first by rewrite mulr_ge0.
- by rewrite addr_ge0 ?mulr_ge0 ?real_power_nonnegative ?inner_norm_nonnegative.
- move=> x y; rewrite /metric_open_ball /= !inner_metric_distanceE=> hx hy.
  have -> : x - y = (x - b0) + (b0 - y) by rewrite addrA subrK.
  apply: le_trans (inner_norm_triangle hX _ _) _.
  rewrite -[x - b0]opprB inner_normN mulr2n mulrDl mul1r.
  by apply: lerD; apply: ltW.
- exact: regularity_lipschitz_ball hf1 hsub hd0 hD.
Qed.

(** Source for [ho_omega_first_expansion]: Federer 5.2.15(9), p. 554,
    with 1.7.9, p. 35: Omega_(i)(x) = sum_q c_q(x) E_q, where
    c_q(x) = <((0, E_q e_i), 0), DG(psi x)> -
      <((0, 0), E_q) ((e_i, 0), 0), D^2 G(psi x)> -
      sum_l (D_i f(x))_l <((0, 0), E_q) ((0, ey_l), 0), D^2 G(psi x)>. *)
Lemma ho_omega_first_expansion (A : X -> S_m H R^o 2) (i : 'I_m) (x : X) :
  regularity_omega V G U f A [:: i] x =
    \sum_(q : I) ((first V G ((0, E q (e i)), 0) (psi x) -
      (second V G ((0, 0), E q) ((e i, 0), 0) (psi x) +
       \sum_(l < k) (Pc l (DY U f [:: i] x) : R^o) *:
         (second V G ((0, 0), E q) ((0, ey l), 0) (psi x) : R^o))) : R^o)
      *: E q.
Proof.
set w := regularity_omega V G U f A [:: i] x.
rewrite [in LHS](regularity_hom_expansion w) /w.
apply: eq_bigr=> q _; congr (_ *: _).
by rewrite regularity_omega_first_value ho_direction_expand.
Qed.

Hypothesis hJ0 : (J0.+1 < n)%N.

(** Source for [ho_omega_coefficient_order_bound]: MK2 thm:ho, proof,
    eq:ho:AO, l. 3020: the coefficient c_q of
    [ho_omega_first_expansion] has the order-j bound
    N B_j + N^2 B_j (1 + k 2^j B_f), j <= J0 + 1, j + 2 < n. *)
Lemma ho_omega_coefficient_order_bound (i : 'I_m) (q : I) (j : nat) :
  (j <= J0.+1)%N -> (j.+2 < n)%N ->
  OB hS j (fun x => ((first V G ((0, E q (e i)), 0) (psi x) -
      (second V G ((0, 0), E q) ((e i, 0), 0) (psi x) +
       \sum_(l < k) (Pc l (DY U f [:: i] x) : R^o) *:
         (second V G ((0, 0), E q) ((0, ey l), 0) (psi x) : R^o))) : R^o))
    (NI%:R * ho_jet_value_bound j +
      (NI%:R * (NI%:R * ho_jet_value_bound j) +
       k%:R * (2 ^+ j * (1 * Bf) * (NI%:R * (NI%:R * ho_jet_value_bound j))))).
Proof.
move=> hjJ' hjn.
have hEq : NP ((0, 0), E q) <= 1.
  by rewrite ho_hom_slot_norm (@ho_rank_one_basis_norm R m k).
have hF1 : OB hS j (fun x => (first V G ((0, E q (e i)), 0) (psi x) : R^o))
    (NI%:R * ho_jet_value_bound j).
  apply: ho_first_order_bound=> //; last exact: ltn_trans hjn.
  rewrite ho_value_slot_norm.
  apply: le_trans (regularity_hom_column_le_norm _ _) _.
  by rewrite (@ho_rank_one_basis_norm R m k).
have hF2 : OB hS j (fun x => (second V G ((0, 0), E q) ((e i, 0), 0) (psi x)
    : R^o)) (NI%:R * (NI%:R * ho_jet_value_bound j)).
  apply: ho_second_order_bound=> //.
  by rewrite ho_point_slot_norm coordinate_basis_inner_norm.
have hDf : OB hY j (DY U f [:: i]) Bf.
  exact: ho_order_bound_lower_le hjJ' (ho_lift_partial_component hKU hf hfB i).
have hc l : OB hS j (fun x => (Pc l (DY U f [:: i] x) : R^o)) (1 * Bf).
  apply: (@ho_order_bound_hom R m U K t delta Y R^o _ _ hY hS (Pc l) 1
    j (DY U f [:: i]) Bf ht hKU ler01 _ hDf).
  move=> w; rewrite scalar_inner_normE mul1r.
  exact: euclidean_coordinate_norm_bound.
have hS2 l : OB hS j (fun x => (second V G ((0, 0), E q) ((0, ey l), 0)
    (psi x) : R^o)) (NI%:R * (NI%:R * ho_jet_value_bound j)).
  apply: ho_second_order_bound=> //.
  by rewrite ho_value_slot_norm coordinate_basis_inner_norm.
have hP l := ho_order_bound_product ht hKU hU (hc l) (hS2 l).
have hsum := @ho_order_bound_sum R m R^o _ hS U K t delta 'I_k j
  (index_enum 'I_k) _ _ ht hKU hU hP.
rewrite sumr_const card_ord in hsum.
have hv := ho_order_bound_add ht hKU hU hF2 hsum.
apply: ho_order_bound_le ht (ho_order_bound_sub ht hKU hU hF1 hv) _.
by rewrite -[_ *+ k]mulr_natl.
Qed.

(** Source for [ho_omega_first_order_bound]: MK2 thm:ho, proof,
    eq:ho:AO, l. 3020, with Federer 5.2.15(9), p. 554: B_1, the
    order-j bound of Omega_(i),
    m k (N B_j + N^2 B_j + k 2^j B_f N^2 B_j), j <= J0 + 1, j + 2 < n. *)
Lemma ho_omega_first_order_bound (A : X -> S_m H R^o 2) (i : 'I_m) (j : nat) :
  (j <= J0.+1)%N -> (j.+2 < n)%N ->
  OB hH j (regularity_omega V G U f A [:: i])
    ((m * k)%:R * (NI%:R * ho_jet_value_bound j +
      (NI%:R * (NI%:R * ho_jet_value_bound j) +
       k%:R * (2 ^+ j * (1 * Bf) *
         (NI%:R * (NI%:R * ho_jet_value_bound j)))))).
Proof.
move=> hjJ hjn.
have hl q := @ho_order_bound_line R m k U K t delta ht hKU j q _ _
  (ho_omega_coefficient_order_bound i q hjJ hjn).
have hsum := @ho_order_bound_sum R m H _ hH U K t delta I j
  (index_enum I) _ _ ht hKU hU hl.
rewrite sumr_const card_prod !card_ord -[_ *+ (m * k)]mulr_natl in hsum.
apply: ho_order_bound_agree hKU _ hsum=> x _.
by rewrite ho_omega_first_expansion.
Qed.
End HoIngredientBounds.
