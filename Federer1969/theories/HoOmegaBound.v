(** MK2.tex, mr:ho:Omega, l. 2187 (eq:ho:Omega-recursion, l. 2196), and
    lem:ho:tower, proof of (est), ll. 2672–2740 (eq:tower:inhomogeneity,
    l. 2700), with Federer (1969), 5.2.15(10), p. 554, and 3.1.11,
    pp. 220–223: order bounds of the maps Omega_s in parametric form.

    The order bounds are those of [ho_order_bound] (HoOrderBound.v):
    t^(size s) (|D_s u|_(oo,K) + t^delta h_delta(D_s u|K)) <= B for
    size s <= j. The coefficient entries are the maps
    y |-> <E_r o E_r', A(y)> for the rank-one basis E_r of
    Hom(R^m, R^(n-m)), r in I = 'I_m * 'I_k, #|I| = m k.

    - [ho_omega_step_order_bound]: an order-j bound of the map Omega'
      of [regularity_linear_omega_step] (MK2 eq:ho:Omega-recursion)
      from order-(j+1) bounds B_Om, B_g, B_A of Omega, g and the
      entries of A:
        #|I| (B_Om / t + #|I| 2^j (B_g / t) (B_A / t)).
    - [ho_omega_bound], [ho_omega_order_bound]: iteration along s for
      Federer's Omega_s ([regularity_omega], recursion
      [regularity_omega_rcons_linear]): from order-(J-1) bounds B_1 of
      the Omega_(i), order-(J - size s) bounds B_f / t^(size s) of the
      D_s f, 1 <= size s (no bound of f itself is used), and
      order-(J-1) bounds B_A of the entries, Omega_s has the
      order-(J - size s) bound [ho_omega_bound] (size s). The bound is
      linear in B_1 and in the product B_f B_A; the closed form
      [ho_omega_bound_closed] is
        (2 + m k)^(2p) 2^J (B_1 + B_f B_A / t^2) / t^(p-1)
      for p = size s >= 1.
    - [ho_size_bound_parts], [ho_partial_form_bounds]: the data of
      [ho_linear_step_estimate]: a sup bound B and the Hölder bound
      B / t^delta from a size bound B; the norm and Hölder bounds
      (m k)^2 B and (m k)^2 B / t^delta of the form D_i A(x) of
      [regularity_linear_partial_form] from size bounds B of the
      partials D_i <E_r o E_r', A(.)>. *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp
  classical_sets constructive_ereal ereal topology lra ring.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates
  FieldCoordinateFunctional EuclideanInnerProduct CoordinateProjection
  EuclideanHomInnerCharts
  EuclideanRankOneInner EuclideanCoordinateMetric EllipticRankOneBounds
  InnerProductUP InnerNorm InnerNormInequalities InnerMetric
  HilbertFormCompactness ProductInner ScalarInnerProduct RealNormUP
  NormDifferentialUP
  NormRegularity NormRegularityOperations NormRegularityLinearMaps
  SymmetricForms SymmetricOperatorNorm EllipticSystemForms RealPower
  HolderConstant FrozenSystemStatements FrozenCoefficientRemainder
  ClassOneWeakHarmonic CurrentMapDifferential
  RegularityStatement RegularityJetPartials RegularityJetRecursion
  RegularityQ2Data RegularityOmega RegularityLinearCalculus
  RegularityLinearStep RegularityOmegaClasses RegularityLinearBallData
  RegularityHolderStep EllipticEnergyComparison HoStatement HoOrderBound.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HoSizeBoundParts.
Variables (R : realType) (m : nat) (W : lmodType R) (C : W -> W -> R).
Hypothesis hC : is_inner_product C.
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NW := (inner_norm hC).
Local Notation T := (inner_metric_space hX).
Local Notation TW := (inner_metric_space hC).

(** Source for [ho_size_bound_parts]: MK2 mr:H:cited, l. 2290: a size
    bound B gives the sup bound B and the Hölder bound B / t^delta. *)
Lemma ho_size_bound_parts (K : set X) (t delta : R) (u : X -> W) (B : R) :
  0 < t -> ho_size_bound hC K t delta u B ->
  (forall x, K x -> NW (u x) <= B) /\
  is_holder_bound (K : set T) (u : T -> TW) delta (B / real_power t delta).
Proof.
move=> ht [a [h [ha [hu [[hh0 hh] hB]]]]].
have hp : 0 < real_power t delta := real_power_gt0 delta ht.
have hph : 0 <= real_power t delta * h by rewrite mulr_ge0 // ltW.
have haB : a <= B by apply: le_trans hB; rewrite lerDl.
have hhB : h <= B / real_power t delta.
  rewrite ler_pdivlMr // mulrC; apply: le_trans hB; rewrite lerDr //.
split; first by move=> x hx; exact: le_trans (hu x hx) haB.
split; first exact: le_trans hhB.
move=> x y hx hy; apply: le_trans (hh x y hx hy) _.
by apply: ler_wpM2r=> //; exact: real_power_nonnegative.
Qed.
End HoSizeBoundParts.

Section HoOmegaBound.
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
Local Notation NS := (fun t : R^o => `|t|).
Local Notation T := (inner_metric_space hX).
Local Notation TS := (inner_metric_space hS).
Local Notation hXY := (product_inner_productP hX hY).
Local Notation hP := (product_inner_productP hXY hH).
Local Notation P := ((X * Y) * H)%type.
Local Notation e := (@coordinate_basis R m).
Local Notation ey := (@coordinate_basis R k).
Local Notation I := ('I_m * 'I_k)%type.
Local Notation E := (fun q : I => euclidean_rank_one_hom (e q.1) (ey q.2)).
Local Notation Pc j := (@field_coordinate_functional R k j).
Local Notation Dy := (regularity_partial hY).
Local Notation DH := (regularity_partial hH).
Local Notation Dsc := (regularity_partial hS).
Local Notation NI := (#|{: I}|%:R : R).

(** Source for [ho_sum_const]: a constant summed over the index set
    I is #|I| times the constant. *)
Lemma ho_sum_const (c : R) : \sum_(r <- index_enum I) c = NI * c.
Proof.
rewrite sumr_const mulr_natl; congr (_ *+ _); exact: eq_card.
Qed.

(** Source for [ho_rank_one_basis_norm]: Federer 1.7.9, p. 35: the
    rank-one basis maps E_r have norm 1. *)
Lemma ho_rank_one_basis_norm (r : I) : NH (E r) = 1.
Proof.
apply: (inner_norm_value _ ler01).
rewrite -(inner_norm_sqr hH) elliptic_rank_one_norm_squared.
have h1 (n : nat) (j : 'I_n) :
    inner_norm (@euclidean_inner_productP R n) (@coordinate_basis R n j)
      = 1.
  apply: (inner_norm_value _ ler01).
  by rewrite euclidean_inner_basis /coordinate_basis ffunE eqxx expr1n.
by rewrite !h1 !expr1n mulr1.
Qed.

(** Source for [ho_line_hom]: the linear map c |-> c E_r from R to
    Hom(R^m, R^(n-m)), Federer 1.7.9, p. 35. *)
Definition ho_line_hom (r : I) : Hom R^o H.
Proof.
apply: (@HomMap R R^o H (fun c : R^o => c *: E r)); apply/asboolP=> a s u.
by rewrite scalerDl scalerA.
Defined.

(** Source for [ho_line_homE]: the value of [ho_line_hom]. *)
Lemma ho_line_homE (r : I) (c : R^o) : ho_line_hom r c = c *: E r.
Proof. by []. Qed.

Variables (U K : set X) (t delta : R).
Hypothesis ht : 0 < t.
Hypothesis hKU : K `<=` U.
Hypothesis hU : forall y, U y -> norm_domain_interior NX U y.

Local Notation OB hC := (fun j u B => ho_order_bound hC U K t delta j u B).

(** Source for [ho_order_bound_line]: Federer 1.7.9, p. 35: the
    order bound of c(.) E_r equals that of the scalar map c. *)
Lemma ho_order_bound_line j (r : I) (c : X -> R^o) (B : R) :
  OB hS j c B -> OB hH j (fun x => c x *: E r) B.
Proof.
move=> hc; rewrite -[B]mul1r.
apply: (@ho_order_bound_hom R m U K t delta R^o H _ _ hS hH (ho_line_hom r)
  1 j c B ht hKU ler01 _ hc).
by move=> w; rewrite ho_line_homE inner_normZ ho_rank_one_basis_norm mulr1
  scalar_inner_normE mul1r.
Qed.

(** Source for [ho_order_bound_sub]: Federer 3.1.1, p. 210: order bounds
    of a difference. *)
Lemma ho_order_bound_sub (W : lmodType R) (C : W -> W -> R)
    (hC : is_inner_product C) j (u v : X -> W) (Bu Bv : R) :
  OB hC j u Bu -> OB hC j v Bv -> OB hC j (fun x => u x - v x) (Bu + Bv).
Proof.
move=> hu hv.
have hv' := ho_order_bound_scale (-1) ht hKU hv.
rewrite normrN normr1 mul1r in hv'.
have := ho_order_bound_add ht hKU hU hu hv'.
have -> : (fun x => u x + (-1) *: v x) = (fun x => u x - v x).
  by apply: funext=> x; rewrite scaleN1r.
by [].
Qed.

(** Source for [ho_omega_step_expansion]: Federer 5.2.15(10), p. 554,
    with the expansions of 1.7.9, p. 35, and 3.1.11, pp. 220–223:
    on U, Omega'(x) = sum_r c_r(x) E_r with
      c_r(x) = <E_r, D_i Omega(x)> -
        sum_r' <e_r'1, D g(x)>_r'2 D_i <E_r' o E_r, A(.)>(x). *)
Lemma ho_omega_step_expansion (A : X -> S_m H R^o 2) (Om : X -> H)
    (g : X -> Y) (i : 'I_m) x :
  (forall tau sigma, norm_class GX GSi U
    (fun y => (A y [tuple tau; sigma] : R^o)) 1) ->
  norm_class GX GY U g 1 -> U x ->
  regularity_linear_omega_step U A Om g i x =
    \sum_(r : I)
      (regularity_inner_functional hH (E r) (DH U Om [:: i] x) -
        \sum_(r' : I) Pc r'.2 (Dy U g [:: r'.1] x) *:
          (Dsc U (fun y => (A y [tuple E r'; E r] : R^o)) [:: i] x : R^o))
      *: E r.
Proof.
move=> hA1 hg1 hx.
rewrite [LHS]regularity_hom_expansion; apply: eq_bigr=> r _.
rewrite (regularity_linear_omega_stepE Om g i (E r) hA1 hx).
rewrite /regularity_linear_functional.
by rewrite (regularity_linear_frozen_partial i (E r) hU hA1 hg1 hx).
Qed.

(** Source for [ho_omega_step_order_bound]: MK2 mr:ho:Omega
    (eq:ho:Omega-recursion), l. 2196, and lem:ho:tower, l. 2700, with
    Federer 5.2.15(10), p. 554: order-(j+1) bounds B_Om, B_g, B_A of
    Omega, g and the entries <E_r o E_r', A(.)> give the order-j bound
      #|I| (B_Om / t + #|I| 2^j (B_g / t) (B_A / t))
    of the map Omega' of [regularity_linear_omega_step]. *)
Lemma ho_omega_step_order_bound j (A : X -> S_m H R^o 2) (Om : X -> H)
    (g : X -> Y) (i : 'I_m) (BA BOm Bg : R) :
  (forall tau sigma : H, norm_class GX GSi U
    (fun y => (A y [tuple tau; sigma] : R^o)) 1) ->
  (forall r r' : I,
    OB hS j.+1 (fun y => (A y [tuple E r; E r'] : R^o)) BA) ->
  OB hH j.+1 Om BOm -> OB hY j.+1 g Bg ->
  OB hH j (regularity_linear_omega_step U A Om g i)
    (NI * (BOm / t + NI * 2 ^+ j * (Bg / t) * (BA / t))).
Proof.
move=> hA1 hA hOm hg.
have hg1 : norm_class GX GY U g 1.
  exact: norm_class_lower (ltn0Sn j) (ho_order_bound_class hg).
have hOmi := ho_order_bound_partial i hOm.
have hc r' : OB hS j (fun x => (Pc r'.2 (Dy U g [:: r'.1] x) : R^o))
    (1 * (Bg / t)).
  apply: (@ho_order_bound_hom R m U K t delta Y R^o _ _ hY hS (Pc r'.2) 1
    j (Dy U g [:: r'.1]) (Bg / t) ht hKU ler01 _
    (ho_order_bound_partial r'.1 hg)).
  move=> w; rewrite scalar_inner_normE mul1r.
  exact: euclidean_coordinate_norm_bound.
have hprod r r' : OB hS j (fun x => (Pc r'.2 (Dy U g [:: r'.1] x) : R^o) *:
    (Dsc U (fun y => (A y [tuple E r'; E r] : R^o)) [:: i] x : R^o))
    (2 ^+ j * (1 * (Bg / t)) * (BA / t)).
  exact: ho_order_bound_product ht hKU hU (hc r')
    (ho_order_bound_partial i (hA r' r)).
have hfirst r : OB hS j
    (fun x => regularity_inner_functional hH (E r) (DH U Om [:: i] x))
    (1 * (BOm / t)).
  apply: (@ho_order_bound_hom R m U K t delta H R^o _ _ hH hS
    (regularity_inner_functional hH (E r)) 1 j (DH U Om [:: i]) (BOm / t)
    ht hKU ler01 _ hOmi).
  move=> w; rewrite scalar_inner_normE.
  have := inner_cauchy hH w (E r).
  by rewrite ho_rank_one_basis_norm mulr1 mul1r.
have hcf r : OB hS j (fun x =>
    regularity_inner_functional hH (E r) (DH U Om [:: i] x) -
    \sum_(r' : I) (Pc r'.2 (Dy U g [:: r'.1] x) : R^o) *:
      (Dsc U (fun y => (A y [tuple E r'; E r] : R^o)) [:: i] x : R^o))
    (BOm / t + NI * 2 ^+ j * (Bg / t) * (BA / t)).
  have hs := ho_order_bound_sum (index_enum I) ht hKU hU (hprod r).
  have := ho_order_bound_sub (hfirst r) hs.
  rewrite ho_sum_const mul1r mul1r.
  by rewrite !mulrA.
have hsum := ho_order_bound_sum (index_enum I) ht hKU hU
  (fun r => ho_order_bound_line r (hcf r)).
rewrite ho_sum_const in hsum.
apply: ho_order_bound_agree hKU _ hsum=> x hx.
by rewrite (ho_omega_step_expansion Om i hA1 hg1 hx).
Qed.

(** Source for [ho_omega_bound]: MK2 lem:ho:tower, l. 2700: the bound
    of Omega_s, size s = p >= 1, at order J - p, from the bound B1 of
    the Omega_(i) (order J - 1), the bounds Bf / t^p of the D_s f
    (order J - p) and the bound BA of the coefficient entries
    (order J). *)
Fixpoint ho_omega_bound (B1 BA Bf : R) (J p : nat) : R :=
  match p with
  | 0 => B1
  | p1.+1 =>
    match p1 with
    | 0 => B1
    | _.+1 => NI * (ho_omega_bound B1 BA Bf J p1 / t +
        NI * 2 ^+ (J - p1.+1)%N * (Bf / t ^+ p1 / t) * (BA / t))
    end
  end.

(** Source for [ho_omega_order_bound]: MK2 lem:ho:tower, l. 2700, and
    Federer 5.2.15(9)–(10), p. 554: order bounds of Federer's maps
    Omega_s along the recursion [regularity_omega_rcons_linear]. *)
Lemma ho_omega_order_bound (V : set P) (G : P -> R^o) (f : X -> Y)
    (A : X -> S_m H R^o 2) (J : nat) (B1 BA Bf : R) :
  (forall tau sigma : H, norm_class GX GSi U
    (fun y => (A y [tuple tau; sigma] : R^o)) 1) ->
  (forall r r' : I,
    OB hS J.-1 (fun y => (A y [tuple E r; E r'] : R^o)) BA) ->
  (forall s : seq 'I_m, (1 <= size s <= J)%N ->
    OB hY (J - size s)%N (Dy U f s) (Bf / t ^+ size s)) ->
  (forall i : 'I_m, OB hH J.-1 (regularity_omega V G U f A [:: i]) B1) ->
  forall s : seq 'I_m, (1 <= size s <= J)%N ->
    OB hH (J - size s)%N (regularity_omega V G U f A s)
      (ho_omega_bound B1 BA Bf J (size s)).
Proof.
move=> hA1 hA hf h1 s; elim/last_ind: s=> [|s i ih] //.
rewrite size_rcons; case: s ih=> [|j s] ih /andP[_ hJ].
  by rewrite /= subn1; exact: h1.
set s1 := j :: s.
have hs1 : (0 < size s1)%N by [].
rewrite (@regularity_omega_rcons_linear R m k V G U f A s1 i hs1).
have hJ1 : (size s1 < J)%N by [].
have hJs : (J - size s1)%N = (J - (size s1).+1).+1.
  by rewrite subnSK.
have hOm := ih (introT andP (conj hs1 (ltnW hJ1))).
rewrite hJs in hOm.
have hg := hf s1 (introT andP (conj hs1 (ltnW hJ1))); rewrite hJs in hg.
have hA' r r' : OB hS (J - (size s1).+1)%N.+1
    (fun y => (A y [tuple E r; E r'] : R^o)) BA.
  apply: ho_order_bound_lower_le (hA r r').
  by rewrite -hJs -subn1; apply: leq_sub2l.
have := ho_omega_step_order_bound i hA1 hA' hOm hg.
by [].
Qed.


(** Source for [ho_partial_form_bounds]: MK2 lem:ho:tower, ll. 2620–2632
    (the bounds of D_i A in eq:tower:nu-bounds), with Federer 1.10.5,
    p. 47: size bounds B of the partials D_i <E_r o E_r', A(.)> on K
    give the norm bound #|I|^2 B and the Hölder bound
    #|I|^2 B / t^delta of the form D_i A(x) of
    [regularity_linear_partial_form] on K. *)
Lemma ho_partial_form_bounds (A : X -> S_m H R^o 2) (i : 'I_m) (B : R) :
  0 <= B -> (forall tau sigma : H, norm_class GX GSi U
    (fun y => (A y [tuple tau; sigma] : R^o)) 1) ->
  (forall r r' : I, ho_size_bound hS K t delta
    (Dsc U (fun y => (A y [tuple E r; E r'] : R^o)) [:: i]) B) ->
  (forall x, K x -> (symmetric_operator_norm GH.1 NS
    (regularity_linear_partial_form U A i x) <= (NI * (NI * B))%:E)%E) /\
  elliptic_coefficient_holder_bound (K : set T)
    (regularity_linear_partial_form U A i) delta
    (NI * (NI * (B / real_power t delta))).
Proof.
move=> hB0 hA1 hB.
have hp : 0 < real_power t delta := real_power_gt0 delta ht.
have hparts r r' := ho_size_bound_parts ht (hB r r').
have hval x r r' : K x ->
    regularity_linear_partial_form U A i x [tuple E r; E r'] =
      Dsc U (fun y => (A y [tuple E r; E r'] : R^o)) [:: i] x.
  by move=> hx; rewrite regularity_linear_partial_formE //; exact: hKU.
split.
  move=> x hx; apply: le_trans (regularity_form_norm_coordinate _) _.
  rewrite lee_fin -ho_sum_const; apply: ler_sum=> r _.
  rewrite -ho_sum_const; apply: ler_sum=> r' _.
  rewrite hval //; have := (hparts r r').1 x hx.
  by rewrite scalar_inner_normE.
split.
  by rewrite !mulr_ge0 // invr_ge0 ltW.
move=> x y hx hy.
apply: le_trans (regularity_form_norm_coordinate _) _.
rewrite lee_fin -mulrA -ho_sum_const; apply: ler_sum=> r _.
rewrite -mulrA -ho_sum_const; apply: ler_sum=> r' _.
have hd := elliptic_form_value_sub (regularity_linear_partial_form U A i x)
  (regularity_linear_partial_form U A i y) (E r) (E r').
rewrite /elliptic_form_value in hd; rewrite hd hval // hval //.
apply: le_trans (((hparts r r').2).2 x y hx hy).
by rewrite inner_metric_distanceE scalar_inner_normE.
Qed.

(** Source for [ho_omega_bound_closed]: MK2 lem:ho:tower, l. 2700, the
    degree of the bound: for p >= 1, N = 2 + #|I| and nonnegative B1,
    BA, Bf,
      ho_omega_bound p <= N^(2p) 2^J (B1 + Bf BA / t^2) / t^(p-1);
    the bound is linear in B1 and in Bf BA. *)
Lemma ho_omega_bound_closed (B1 BA Bf : R) (J p : nat) :
  0 <= B1 -> 0 <= BA -> 0 <= Bf ->
  ho_omega_bound B1 BA Bf J p.+1 <=
    (2 + NI) ^+ (2 * p.+1) * (2 ^+ J * (B1 + Bf * BA / t ^+ 2) / t ^+ p).
Proof.
move=> hB1 hBA hBf.
set N := 2 + NI; set Z := B1 + Bf * BA / t ^+ 2.
have hNI : 0 <= NI by [].
have hN1 : 1 <= N by rewrite /N -addrA ler_wpDr // ler1n.
have hN0 : 0 <= N := le_trans ler01 hN1.
have ht0 : t != 0 by rewrite gt_eqF.
have hX : 0 <= Bf * BA / t ^+ 2.
  by apply: divr_ge0; [exact: mulr_ge0|exact: ltW (exprn_gt0 2 ht)].
have hZ : 0 <= Z by rewrite addr_ge0.
have h2J : 1 <= (2 : R) ^+ J by rewrite exprn_ege1 // ler1n.
have h20 : 0 <= (2 : R) ^+ J := le_trans ler01 h2J.
have htq q : 0 < t ^+ q := exprn_gt0 q ht.
have hW q : 0 <= 2 ^+ J * Z / t ^+ q.
  by apply: divr_ge0; [exact: mulr_ge0|exact: ltW].
have hNp q : 1 <= N ^+ q by rewrite exprn_ege1.
have hN2 : 1 < N.
  by apply: (@lt_le_trans _ _ 2); [rewrite ltr1n|rewrite /N lerDl ler0n].
have hNle q : (0 < q)%N -> N <= N ^+ q.
  by move=> hq; rewrite -[N in N <= _]expr1 ler_eXn2l.
elim: p=> [|p ih].
  rewrite /= expr0 divr1 muln1.
  apply: (@le_trans _ _ Z); first by rewrite lerDl.
  rewrite -[Z in Z <= _]mul1r.
  apply: ler_pM; [exact: ler01|exact: hZ|exact: hNp|].
  by rewrite -[Z in Z <= _]mul1r; apply: ler_wpM2r.
rewrite [ho_omega_bound _ _ _ _ _]/=.
rewrite -/(ho_omega_bound B1 BA Bf J p.+1).
set b := ho_omega_bound B1 BA Bf J p.+1 in ih *.
set W := 2 ^+ J * Z / t ^+ p.+1.
have hW0 : 0 <= W := hW p.+1.
have ha : b / t <= N ^+ (2 * p.+1) * W.
  have -> : N ^+ (2 * p.+1) * W =
      N ^+ (2 * p.+1) * (2 ^+ J * Z / t ^+ p) / t.
    by rewrite /W exprS invfM; ring.
  by rewrite ler_pM2r ?invr_gt0.
have hb : NI * 2 ^+ (J - p.+2)%N * (Bf / t ^+ p.+1 / t) * (BA / t) <=
    N ^+ (2 * p.+1) * W.
  have -> : NI * 2 ^+ (J - p.+2)%N * (Bf / t ^+ p.+1 / t) * (BA / t) =
      NI * 2 ^+ (J - p.+2)%N * (Bf * BA / t ^+ 2) / t ^+ p.+1.
    by field; rewrite ?expf_neq0 ?ht0.
  apply: (@le_trans _ _ (NI * W)).
    have hle : 2 ^+ (J - p.+2)%N * (Bf * BA / t ^+ 2) <= 2 ^+ J * Z.
      apply: ler_pM; [by apply: exprn_ge0; exact: ler0n|exact: hX| |].
        by rewrite ler_eXn2l ?ltr1n // leq_subr.
      by rewrite /Z lerDr.
    apply: (@le_trans _ _
      (NI * (2 ^+ (J - p.+2)%N * (Bf * BA / t ^+ 2)) / t ^+ p.+1)).
      by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
    rewrite [X in _ <= X]mulrA; apply: ler_wpM2r.
      by rewrite invr_ge0 ltW.
    exact: ler_wpM2l.
  apply: ler_wpM2r=> //; apply: le_trans (hNle _ _).
    by rewrite /N lerDr ler0n.
  by rewrite muln_gt0.
apply: (@le_trans _ _ (NI * (2 * (N ^+ (2 * p.+1) * W)))).
  apply: ler_wpM2l=> //.
  have -> : 2 * (N ^+ (2 * p.+1) * W) =
      N ^+ (2 * p.+1) * W + N ^+ (2 * p.+1) * W by ring.
  exact: lerD ha hb.
have -> : (2 * p.+2 = 2 + 2 * p.+1)%N by rewrite mulnS.
have -> : NI * (2 * (N ^+ (2 * p.+1) * W)) =
    NI * 2 * N ^+ (2 * p.+1) * W by ring.
rewrite exprD; apply: ler_wpM2r=> //.
apply: ler_wpM2r; first exact: exprn_ge0.
rewrite expr2 mulrC; apply: ler_pM=> //.
all: by rewrite /N ?lerDl ?lerDr ?ler0n.
Qed.
End HoOmegaBound.
