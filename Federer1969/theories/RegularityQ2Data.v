(** Federer (1969), 5.2.15, pp. 555–556: the maps A_nu, P_nu and Q_nu
    of the case q = 2. With psi(x) = [x, f(x), Df(x)], t = nu^-1 and
    phi_nu(s, x) = psi(x) + s (psi(x + t e_i) - psi(x)),
      <sigma o tau, A_nu(x)> = int_0^1 <(0,0,sigma) o (0,0,tau),
                                      D^2 G[phi_nu(s, x)]> ds,
      sigma . P_nu(x) = int_0^1 <[0, sigma(e_i), 0], DG[psi(x + s t e_i)]> ds,
      sigma . Q_nu(x) = int_0^1 <[0, 0, sigma] o [e_i, f_nu(x), 0],
                                      D^2 G[phi_nu(s, x)]> ds.
    The maps are defined for all x by expansions in the orthonormal
    basis of rank-one maps of Hom(R^m, R^(n-m)), with averages of
    integrands whose slots are constant; the defining identities of
    Federer hold when G is of class 2 on an open set V containing the
    relevant segments. A symmetric two-form is built from a symmetric
    bilinear map by 1.10.1, pp. 43–44, and D^2 G(z) is symmetric by
    3.1.11, p. 220. The averages over 0 <= s <= 1 are those of
    [segment_average]. *)
From mathcomp Require Import all_boot all_order all_algebra fingroup perm boolp
  classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import Hom TensorUP TensorFamilyUP FamilyUpdate Bilinear
  GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct
  EuclideanHomInnerCharts EuclideanRankOneInner InnerProductUP InnerNorm
  InnerMetric HilbertFormCompactness ProductInner ScalarInnerProduct
  RealNormUP NormMetric NormRegularity NormClassOneUP NormClassHigherUP
  NormClassHigherFields NormHigherDifferentialUP NormHigherDifferential
  NormHigherDifferentialSymmetry FiniteArgumentPermutation
  ContinuousMultilinearUP ContinuousMultilinearSealed
  ContinuousMultilinearEvaluationBound ContinuousMultilinearNorm
  NormClassZeroPostcompose
  NormDifferentialAffineLine NormClassHigherDerivative
  PartialFunctionUP PartialFunctionExtensionSealed SymmetricForms
  EllipticSystemForms EllipticSymbolOperator EllipticCoordinateEnergy
  FrozenCoefficientRemainder CurrentMapDifferential RegularityStatement
  NormClassZeroComposition NormClassHigherDerivative EllipticTestGradient
  SegmentAverage SegmentAverageCalculus DifferenceQuotientBasics
  RegularitySetup.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section RegularityBlockForm.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation Q := (@euclidean_hom_inner_product R m k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation I := ('I_m * 'I_k)%type.
Local Notation ex := (@coordinate_basis R m).
Local Notation ey := (@coordinate_basis R k).
Local Notation E := (fun q : I => euclidean_rank_one_hom (ex q.1) (ey q.2)).

(** Source for [regularity_hom_expansion]: Federer 1.7.9, p. 35, each
    sigma in Hom(R^m, R^(n-m)) is the sum of (sigma . E_q) E_q over the
    orthonormal basis of rank-one maps E_q. *)
Lemma regularity_hom_expansion (s : H) : s = \sum_(q : I) Q s (E q) *: E q.
Proof.
rewrite [s in LHS]elliptic_coordinate_hom_expansion.
by apply: eq_bigr=> q _; rewrite elliptic_rank_one_pairing.
Qed.

(** Source for [regularity_hom_coefficients]: Federer 1.7.9, p. 35,
    the element of Hom(R^m, R^(n-m)) with coefficients c_q. *)
Definition regularity_hom_coefficients (c : I -> R) : H :=
  \sum_(q : I) c q *: E q.

(** Source for [regularity_hom_coefficientsE]: Federer 1.7.9, p. 35,
    the inner product with the element of coefficients c_q. *)
Lemma regularity_hom_coefficientsE (c : I -> R) (s : H) :
  Q (regularity_hom_coefficients c) s = \sum_(q : I) c q * Q s (E q).
Proof.
rewrite /regularity_hom_coefficients (inner_symmetric hH).
rewrite (big_morph (Q s) (bilDr (inner_bilinear hH) s)
  (bil0r (inner_bilinear hH) s)).
by apply: eq_bigr=> q _; rewrite (bilZr (inner_bilinear hH)).
Qed.

Variable F : H -> H -> R^o.

(** Source for [regularity_block_bilinear]: the symmetric bilinear map
    on Hom(R^m, R^(n-m)) with the symmetrised coefficients of F in the
    basis E_q, Federer 1.10.1, pp. 43–44. *)
Definition regularity_block_bilinear (s u : H) : R^o :=
  \sum_(q : I) \sum_(r : I)
    ((F (E q) (E r) + F (E r) (E q)) / 2) * (Q s (E q) * Q u (E r)).

Local Lemma block_linear_l u : linear (regularity_block_bilinear ^~ u).
Proof.
move=> a s s'; rewrite /regularity_block_bilinear /= scaler_sumr -big_split.
apply: eq_bigr=> q _; rewrite scaler_sumr -big_split; apply: eq_bigr=> r _.
rewrite (bilDl (inner_bilinear hH)) (bilZl (inner_bilinear hH)).
by rewrite /GRing.scale /=; ring.
Qed.

Local Lemma block_linear_r s : linear (regularity_block_bilinear s).
Proof.
move=> a u u'; rewrite /regularity_block_bilinear /= scaler_sumr -big_split.
apply: eq_bigr=> q _; rewrite scaler_sumr -big_split; apply: eq_bigr=> r _.
rewrite (bilDl (inner_bilinear hH)) (bilZl (inner_bilinear hH)).
by rewrite /GRing.scale /=; ring.
Qed.

Local Lemma block_bilinear : bilinear regularity_block_bilinear.
Proof. by split; [exact: block_linear_l|exact: block_linear_r]. Qed.

Local Lemma block_symmetric s u :
  regularity_block_bilinear s u = regularity_block_bilinear u s.
Proof.
rewrite /regularity_block_bilinear exchange_big /=.
apply: eq_bigr=> q _; apply: eq_bigr=> r _.
by rewrite addrC mulrC [Q s _ * _]mulrC mulrC.
Qed.

(** Source for [regularity_block_form]: the symmetric two-form on
    Hom(R^m, R^(n-m)) associated with F, Federer 1.10.1, pp. 43–44;
    for symmetric bilinear F it is the form with values F, see
    [regularity_block_formE]. *)
Definition regularity_block_form : S_m H R^o 2 :=
  @two_form_of_bilinear R H R^o regularity_block_bilinear block_bilinear
    block_symmetric.

(** Source for [regularity_block_formE]: Federer 1.10.1, pp. 43–44,
    a symmetric bilinear map F is the two-form [regularity_block_form]. *)
Lemma regularity_block_formE (s u : H) :
  bilinear F -> (forall s' u', F s' u' = F u' s') ->
  regularity_block_form [tuple s; u] = F s u.
Proof.
move=> [hl hr] hs.
rewrite /regularity_block_form two_form_of_bilinearE.
rewrite [in RHS](regularity_hom_expansion s).
rewrite (linear_fun_sum (hl u)).
rewrite /regularity_block_bilinear; apply: eq_bigr=> q _.
rewrite (linZ (hl u)) [in RHS](regularity_hom_expansion u).
rewrite (linear_fun_sum (hr _)) scaler_sumr; apply: eq_bigr=> r _.
rewrite (linZ (hr _)) (hs (E r) (E q)) /GRing.scale /=.
have -> : (F (E q) (E r) + F (E q) (E r)) / 2 = F (E q) (E r) by field.
ring.
Qed.
End RegularityBlockForm.

Section RegularitySegmentSums.
Variable R : realType.

(** Source for [segment_regular_sum]: Federer 2.5.17, p. 111, finite
    sums of continuous integrands, as used in 5.2.15, p. 555. *)
Lemma segment_regular_sum (J : Type) (r : seq J) (g : J -> R -> R) :
  (forall q, segment_regular (g q)) ->
  segment_regular (fun s => \sum_(q <- r) g q s).
Proof.
move=> hg; elim: r=> [|q r ih].
  have -> : (fun s : R => \sum_(q <- [::]) g q s) = fun _ => 0.
    by apply: funext=> s; rewrite big_nil.
  exact: segment_regular_const.
have -> : (fun s => \sum_(j <- q :: r) g j s) =
    fun s => g q s + \sum_(j <- r) g j s.
  by apply: funext=> s; rewrite big_cons.
exact: segment_regular_add.
Qed.

(** Source for [segment_average_sum]: Federer 2.5.17, p. 111, the
    average of a finite sum, as used in 5.2.15, p. 555. *)
Lemma segment_average_sum (J : Type) (r : seq J) (g : J -> R -> R) :
  (forall q, segment_regular (g q)) ->
  segment_average (fun s => \sum_(q <- r) g q s) =
    \sum_(q <- r) segment_average (g q).
Proof.
move=> hg; elim: r=> [|q r ih].
  rewrite big_nil (segment_average_ext (h := fun _ => 0)); last first.
    by move=> s _; rewrite big_nil.
  exact: segment_average_const.
rewrite big_cons (segment_average_ext
  (h := fun s => g q s + \sum_(j <- r) g j s)); last first.
  by move=> s _; rewrite big_cons.
by rewrite segment_average_add // ?ih //; exact: segment_regular_sum.
Qed.
End RegularitySegmentSums.

Section RegularityJets.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation hXY := (product_inner_productP hX hY).
Local Notation hP := (product_inner_productP hXY hH).
Local Notation P := ((X * Y) * H)%type.
Local Notation NP := (inner_norm hP).
Local Notation GP := (inner_norm_real_norm hP).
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
Local Notation D := (@current_map_differential R m k).
Local Notation J := (@regularity_integrand_jet R m k).
Variables (V : set P) (G : P -> R^o).

Local Lemma pair1_with (w v : P) :
  @family_with 1 (fun _ => P) [ffun j => tnth [tuple w] j] ord0 v =
    [ffun j => tnth [tuple v] j].
Proof. by apply/ffunP=> j; rewrite (ord1 j) family_with_in !ffunE. Qed.

Local Lemma pair2_with0 (w1 w2 v : P) :
  @family_with 2 (fun _ => P) [ffun j => tnth [tuple w1; w2] j] ord0 v =
    [ffun j => tnth [tuple v; w2] j].
Proof.
apply/ffunP=> j; case: j=> [[|[|j]] hj] //.
- by rewrite (_ : Ordinal hj = ord0) ?family_with_in ?ffunE //;
    exact: val_inj.
- rewrite family_with_out; last by apply/eqP=> /(congr1 val).
  by rewrite !ffunE.
Qed.

Local Lemma pair2_with1 (w1 w2 v : P) :
  @family_with 2 (fun _ => P) [ffun j => tnth [tuple w1; w2] j] ord_max v =
    [ffun j => tnth [tuple w1; v] j].
Proof.
apply/ffunP=> j; case: j=> [[|[|j]] hj] //.
- rewrite family_with_out; last by apply/eqP=> /(congr1 val).
  by rewrite !ffunE.
- by rewrite (_ : Ordinal hj = ord_max) ?family_with_in ?ffunE //;
    exact: val_inj.
Qed.

(** Source for [regularity_first_linear]: Federer 3.1.11, p. 219,
    the value <w, DG(z)> is linear in w. *)
Lemma regularity_first_linear (z : P) :
  linear (fun w : P => (regularity_first V G w z : R^o)).
Proof.
have hm := continuous_multilinear_evaluation (hZG 1%N) (J V G 1 z).
have h := hm [ffun j => tnth [tuple (0 : P)] j] ord0.
move=> a u w; have := h a u w; rewrite /= !pair1_with.
by rewrite /regularity_first.
Qed.

(** Source for [regularity_second_bilinear]: Federer 3.1.11, p. 219,
    the value <w1 o w2, D^2 G(z)> is bilinear in (w1, w2). *)
Lemma regularity_second_bilinear (z : P) :
  bilinear (fun w1 w2 : P => (regularity_second V G w1 w2 z : R^o)).
Proof.
have hm := continuous_multilinear_evaluation (hZG 2%N) (J V G 2 z).
split=> [w2|w1] a u w.
- have := hm [ffun j => tnth [tuple (0 : P); w2] j] ord0 a u w.
  by rewrite /= !pair2_with0 /regularity_second.
- have := hm [ffun j => tnth [tuple w1; (0 : P)] j] ord_max a u w.
  by rewrite /= !pair2_with1 /regularity_second.
Qed.

(** Source for [regularity_jet_fields]: Federer 3.1.11, pp. 218–220,
    for G of class 2 on V the total representatives of DG and D^2 G
    are actual differentials on V and are continuous there. *)
Lemma regularity_jet_fields :
  norm_class GP GS V G 2 ->
  forall j, (j <= 2)%N ->
    (forall z, V z -> has_norm_higher_differential NP evG ZNG V G j z
      (J V G j z)) /\
    norm_class_zero NP (ZNG j) V (J V G j).
Proof.
move=> hG j hj.
have [Df [hD hc]] := @norm_class_higher_fields R P R^o NP NS GP GS ZG evG
  ZNG hZG V G 2 hG.
have hJ z : V z -> J V G j z = Df j z.
  move=> hz; apply: (@segment_jet_value R P NP GP ZG evG ZNG hZG V G j).
  exact: hD.
split; first by move=> z hz; rewrite hJ //; exact: hD.
apply: (norm_class_zero_domain_agreement (f := Df j)) (hc j hj).
by move=> z hz; rewrite hJ.
Qed.

(** Source for [regularity_second_symmetric]: D^2 G(z) is symmetric,
    Federer 3.1.11, p. 220. *)
Lemma regularity_second_symmetric (w1 w2 z : P) :
  norm_class GP GS V G 2 -> V z ->
  regularity_second V G w1 w2 z = regularity_second V G w2 w1 z.
Proof.
move=> hG hz.
have hD := (regularity_jet_fields hG (leqnn 2)).1 z hz.
have h := @norm_higher_differential_symmetric R P R^o NP NS GP GS ZG evG
  ZNG hZG V G 2 z (J V G 2 z) hD (tperm ord0 ord_max)
  [ffun j => tnth [tuple w1; w2] j].
rewrite /regularity_second -h; congr (evG 2 _ _).
apply/ffunP=> j; rewrite !ffunE.
case: j=> [[|[|j]] hj] //.
- by rewrite (_ : Ordinal hj = ord0) ?tpermL //; exact: val_inj.
- by rewrite (_ : Ordinal hj = ord_max) ?tpermR //; exact: val_inj.
Qed.

(** Source for [regularity_first_class_zero]: Federer 3.1.11,
    p. 220, z |-> <w, DG(z)> is continuous on V for G of class 2. *)
Lemma regularity_first_class_zero (w : P) :
  norm_class GP GS V G 2 ->
  norm_class_zero NP NS V (fun z => (regularity_first V G w z : R^o)).
Proof.
move=> hG; have hc := (regularity_jet_fields hG (isT : (1 <= 2)%N)).2.
have hb := continuous_multilinear_evaluation_bounded GP (hZG 1%N)
  [ffun j => tnth [tuple w] j].
exact: (@norm_class_zero_postcompose R P (ZG 1%N) R^o NP (ZNG 1%N) NS
  (continuous_multilinear_norm_is_norm GS (hZG 1%N)) V (J V G 1) _ hc hb).
Qed.

(** Source for [regularity_second_class_zero]: Federer 3.1.11,
    p. 220, z |-> <w1 o w2, D^2 G(z)> is continuous on V for G of
    class 2. *)
Lemma regularity_second_class_zero (w1 w2 : P) :
  norm_class GP GS V G 2 ->
  norm_class_zero NP NS V
    (fun z => (regularity_second V G w1 w2 z : R^o)).
Proof.
move=> hG; have hc := (regularity_jet_fields hG (leqnn 2)).2.
have hb := continuous_multilinear_evaluation_bounded GP (hZG 2%N)
  [ffun j => tnth [tuple w1; w2] j].
exact: (@norm_class_zero_postcompose R P (ZG 2%N) R^o NP (ZNG 2%N) NS
  (continuous_multilinear_norm_is_norm GS (hZG 2%N)) V (J V G 2) _ hc hb).
Qed.

(** Source for [regularity_second_segment_regular]: Federer 5.2.15,
    p. 555, the integrand of A_nu and Q_nu is continuous in s on
    [0, 1] when the segment lies in V. *)
Lemma regularity_second_segment_regular (w1 w2 a v : P) :
  norm_class GP GS V G 2 -> (forall s, 0 <= s <= 1 -> V (a + s *: v)) ->
  segment_regular (fun s => regularity_second V G w1 w2 (a + s *: v)).
Proof.
move=> hG hseg; exists (fun s => V (a + s *: v)); split=> //.
exact: (@norm_class_zero_along_affine_line R P R^o NP NS GP V _ a v
  (regularity_second_class_zero w1 w2 hG)).
Qed.
End RegularityJets.

Section RegularityQ2Maps.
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
Local Notation NS := (fun t : R^o => `|t|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation Q := (@euclidean_hom_inner_product R m k).
Local Notation D := (@current_map_differential R m k).
Local Notation I := ('I_m * 'I_k)%type.
Local Notation e := (@coordinate_basis R m).
Local Notation ey := (@coordinate_basis R k).
Local Notation E := (fun q : I => euclidean_rank_one_hom (e q.1) (ey q.2)).

(** Source for [regularity_hom_of]: Federer 1.7.9, p. 35, the
    element of Hom(R^m, R^(n-m)) representing a linear functional
    through the inner product, by its expansion in the basis E_q. *)
Definition regularity_hom_of (l : H -> R^o) : H :=
  \sum_(q : I) l (E q) *: E q.

(** Source for [regularity_hom_ofE]: Federer 1.7.9, p. 35,
    [regularity_hom_of l] . sigma = l(sigma) for linear l. *)
Lemma regularity_hom_ofE (l : H -> R^o) (s : H) :
  linear l -> Q (regularity_hom_of l) s = l s.
Proof.
move=> hl; rewrite [in RHS](regularity_hom_expansion s) (linear_fun_sum hl).
rewrite /regularity_hom_of (inner_symmetric hH).
rewrite (big_morph (Q s) (bilDr (inner_bilinear hH) s)
  (bil0r (inner_bilinear hH) s)).
apply: eq_bigr=> q _; rewrite (bilZr (inner_bilinear hH)) (linZ hl).
exact: mulrC.
Qed.

Local Lemma pair_affine (a : R) (p q : P) :
  a *: p + q = ((a *: p.1.1 + q.1.1, a *: p.1.2 + q.1.2), a *: p.2 + q.2).
Proof. by case: p q=> [[? ?] ?] [[? ?] ?]. Qed.

Local Lemma pair_sub (p q : P) :
  p - q = ((p.1.1 - q.1.1, p.1.2 - q.1.2), p.2 - q.2).
Proof. by case: p q=> [[? ?] ?] [[? ?] ?]. Qed.

(** Source for [regularity_hom_slot_linear]: Federer 5.2.15, p. 555,
    sigma |-> [0, 0, sigma] is linear. *)
Lemma regularity_hom_slot_linear :
  linear (fun s : H => ((0, 0), s) : P).
Proof. by move=> a u v; rewrite pair_affine /= !scaler0 !addr0. Qed.

(** Source for [regularity_coordinate_slot_linear]: Federer 5.2.15,
    p. 555, sigma |-> [0, sigma(e_i), 0] is linear. *)
Lemma regularity_coordinate_slot_linear (i : 'I_m) :
  linear (fun s : H => ((0, s (e i)), 0) : P).
Proof.
by move=> a u v; rewrite pair_affine /= !scaler0 !addr0.
Qed.

Variables (V : set P) (G : P -> R^o).

(** Source for [regularity_first_average_linear]: Federer 5.2.15,
    p. 555, the average of <L(sigma), DG(z(s))> over 0 <= s <= 1 is
    linear in sigma for linear L. *)
Lemma regularity_first_average_linear (L : H -> P) (z : R -> P) :
  linear L ->
  (forall w, segment_regular (fun s => regularity_first V G w (z s))) ->
  linear (fun s : H =>
    (segment_average (fun r => regularity_first V G (L s) (z r)) : R^o)).
Proof.
move=> hL hreg a u v.
rewrite (segment_average_ext (h := fun r =>
  a * regularity_first V G (L u) (z r) + regularity_first V G (L v) (z r))).
  rewrite segment_average_add ?segment_average_scale //.
  exact: segment_regular_scale.
move=> r _; have h := regularity_first_linear V G (z r) a (L u) (L v).
by rewrite /= in h; rewrite hL h.
Qed.

(** Source for [regularity_second_average_linear_l]: Federer 5.2.15,
    p. 555, the average of <L(sigma) o w2, D^2 G(z(s))> is linear in
    sigma for linear L. *)
Lemma regularity_second_average_linear_l (L : H -> P) (w2 : P)
    (z : R -> P) :
  linear L ->
  (forall w, segment_regular (fun s => regularity_second V G w w2 (z s))) ->
  linear (fun s : H =>
    (segment_average (fun r => regularity_second V G (L s) w2 (z r)) : R^o)).
Proof.
move=> hL hreg a u v.
rewrite (segment_average_ext (h := fun r =>
  a * regularity_second V G (L u) w2 (z r) +
    regularity_second V G (L v) w2 (z r))).
  rewrite segment_average_add ?segment_average_scale //.
  exact: segment_regular_scale.
move=> r _; have h := (regularity_second_bilinear V G (z r)).1 w2 a (L u) (L v).
by rewrite /= in h; rewrite hL h.
Qed.

(** Source for [regularity_second_average_linear_r]: Federer 5.2.15,
    p. 555, the average of <w1 o L(sigma), D^2 G(z(s))> is linear in
    sigma for linear L. *)
Lemma regularity_second_average_linear_r (L : H -> P) (w1 : P)
    (z : R -> P) :
  linear L ->
  (forall w, segment_regular (fun s => regularity_second V G w1 w (z s))) ->
  linear (fun s : H =>
    (segment_average (fun r => regularity_second V G w1 (L s) (z r)) : R^o)).
Proof.
move=> hL hreg a u v.
rewrite (segment_average_ext (h := fun r =>
  a * regularity_second V G w1 (L u) (z r) +
    regularity_second V G w1 (L v) (z r))).
  rewrite segment_average_add ?segment_average_scale //.
  exact: segment_regular_scale.
move=> r _; have h := (regularity_second_bilinear V G (z r)).2 w1 a (L u) (L v).
by rewrite /= in h; rewrite hL h.
Qed.

(** Source for [regularity_hessian_block]: the form
    <(0,0,sigma) o (0,0,tau), D^2 G(z)> on Hom(R^m, R^(n-m)), Federer
    5.2.15(5), p. 554. *)
Definition regularity_hessian_block (z : P) : S_m H R^o 2 :=
  regularity_block_form (fun s u : H =>
    (regularity_second V G ((0, 0), s) ((0, 0), u) z : R^o)).

(** Source for [regularity_hessian_blockE]: Federer 5.2.15(5),
    p. 554, with the symmetry of D^2 G(z) of 3.1.11, p. 220. *)
Lemma regularity_hessian_blockE (z : P) (s u : H) :
  norm_class GP GS V G 2 -> V z ->
  regularity_hessian_block z [tuple s; u] =
    regularity_second V G ((0, 0), s) ((0, 0), u) z.
Proof.
move=> hG hz; rewrite /regularity_hessian_block regularity_block_formE //.
  have [hl hr] := regularity_second_bilinear V G z.
  split=> [w|w] a p q.
  - have h := hl ((0, 0), w) a ((0, 0), p) ((0, 0), q).
    by rewrite /= in h; rewrite /= regularity_hom_slot_linear h.
  - have h := hr ((0, 0), w) a ((0, 0), p) ((0, 0), q).
    by rewrite /= in h; rewrite /= regularity_hom_slot_linear h.
by move=> p q; exact: regularity_second_symmetric.
Qed.

Variables (U : set X) (f : X -> Y) (i : 'I_m) (t : R).
Local Notation psi := (regularity_lift U f).

(** Source for [regularity_lift_class_zero]: psi(x) = [x, f(x), Df(x)]
    of Federer 5.2.15(3), p. 554, is continuous on U for f of class
    1, with the product norm of 1.7.11, p. 36. *)
Lemma regularity_lift_class_zero :
  norm_class GX GY U f 1%N -> norm_class_zero NX NP U psi.
Proof.
move=> hf.
have hf0 : norm_class_zero NX NY U f := norm_class_continuous hf.
have hD := elliptic_gradient_hilbert_continuous hf.
move=> a ha; split; first exact: (hf0 a ha).1.
move=> eps he.
have he3 : 0 < eps / 3 by rewrite divr_gt0.
have [d1 [hd1 h1]] := (hf0 a ha).2 _ he3.
have [d2 [hd2 h2]] := (hD a ha).2 _ he3.
exists (Num.min (eps / 3) (Num.min d1 d2)); split.
  by rewrite !lt_min he3 hd1 hd2.
move=> u hu; rewrite !lt_min=> /andP [hu3 /andP [hu1 hu2]].
apply: le_lt_trans (regularity_product_norm_le _) _.
rewrite /regularity_lift pair_sub /= [a + u - a]addrC addKr.
have := h1 u hu hu1; have := h2 u hu hu2; lra.
Qed.

(** Source for [regularity_segment]: phi_nu(s, x) = psi(x) +
    s (psi(x + t e_i) - psi(x)) with t = nu^-1, Federer 5.2.15,
    p. 555. *)
Definition regularity_segment (x : X) (s : R) : P :=
  psi x + s *: (psi (x + t *: e i) - psi x).

(** Source for [regularity_q2_entry]: the value
    <sigma o tau, A_nu(x)> = int_0^1 <(0,0,sigma) o (0,0,tau),
    D^2 G[phi_nu(s, x)]> ds, Federer 5.2.15, p. 555. *)
Definition regularity_q2_entry (x : X) (s u : H) : R^o :=
  segment_average (fun r =>
    regularity_second V G ((0, 0), s) ((0, 0), u) (regularity_segment x r)).

(** Source for [regularity_q2_coefficient]: A_nu(x) in Federer 5.2.15,
    p. 555, for q = 2. *)
Definition regularity_q2_coefficient (x : X) : S_m H R^o 2 :=
  regularity_block_form (regularity_q2_entry x).

(** Source for [regularity_q2_P]: P_nu(x) with
    sigma . P_nu(x) = int_0^1 <[0, sigma(e_i), 0], DG[psi(x + s t e_i)]>
    ds, Federer 5.2.15, p. 555. *)
Definition regularity_q2_P (x : X) : H :=
  regularity_hom_of (fun s : H => (segment_average (fun r =>
    regularity_first V G ((0, s (e i)), 0) (psi (x + (r * t) *: e i)))
    : R^o)).

(** Source for [regularity_q2_Q]: Q_nu(x) with
    sigma . Q_nu(x) = int_0^1 <[0, 0, sigma] o [e_i, f_nu(x), 0],
    D^2 G[phi_nu(s, x)]> ds, Federer 5.2.15, p. 555. *)
Definition regularity_q2_Q (x : X) : H :=
  regularity_hom_of (fun s : H => (segment_average (fun r =>
    regularity_second V G ((0, 0), s)
      ((e i, difference_quotient f i t x), 0) (regularity_segment x r))
    : R^o)).

Section Values.
Hypothesis hG : norm_class GP GS V G 2.

(** Source for [regularity_q2_coefficientE]: Federer 5.2.15, p. 555,
    the defining identity of A_nu(x) when the segment phi_nu([0, 1], x)
    lies in V. *)
Lemma regularity_q2_coefficientE (x : X) (s u : H) :
  (forall r, 0 <= r <= 1 -> V (regularity_segment x r)) ->
  regularity_q2_coefficient x [tuple s; u] = regularity_q2_entry x s u.
Proof.
move=> hseg.
have hreg w1 w2 : segment_regular (fun r =>
    regularity_second V G w1 w2 (regularity_segment x r)).
  exact: regularity_second_segment_regular.
rewrite /regularity_q2_coefficient regularity_block_formE //.
  split=> [w|w].
  - apply: (regularity_second_average_linear_l
      (L := fun s : H => ((0, 0), s) : P) (w2 := ((0, 0), w))
      (z := regularity_segment x)) => //.
    exact: regularity_hom_slot_linear.
  - apply: (regularity_second_average_linear_r
      (L := fun s : H => ((0, 0), s) : P) (w1 := ((0, 0), w))
      (z := regularity_segment x)) => //.
    exact: regularity_hom_slot_linear.
move=> p q; apply: segment_average_ext=> r hr.
exact: regularity_second_symmetric (hseg r hr).
Qed.

(** Source for [regularity_q2_PE]: Federer 5.2.15, p. 555, the
    defining identity of P_nu(x) when the segment from x to
    x + t e_i lies in U. *)
Lemma regularity_q2_PE (x : X) (s : H) :
  norm_class GX GY U f 1%N -> (forall y, U y -> V (psi y)) ->
  (forall r, 0 <= r <= 1 -> U (x + (r * t) *: e i)) ->
  Q (regularity_q2_P x) s = segment_average (fun r =>
    regularity_first V G ((0, s (e i)), 0) (psi (x + (r * t) *: e i))).
Proof.
move=> hf hUV hline; rewrite /regularity_q2_P regularity_hom_ofE //.
apply: regularity_first_average_linear.
  exact: regularity_coordinate_slot_linear.
move=> w.
have hc := norm_class_zero_composition (regularity_lift_class_zero hf)
  (regularity_first_class_zero w hG).
have hl := @norm_class_zero_along_affine_line R X R^o NX NS GX _ _ x
  (t *: e i) hc.
have -> : (fun r => regularity_first V G w (psi (x + (r * t) *: e i))) =
    (fun r => regularity_first V G w (psi (x + r *: (t *: e i)))).
  by apply: funext=> r; rewrite scalerA.
exists (fun r => U (x + r *: (t *: e i)) /\ V (psi (x + r *: (t *: e i)))).
split=> // r hr; rewrite scalerA; split; first exact: hline.
exact: hUV (hline r hr).
Qed.

(** Source for [regularity_q2_QE]: Federer 5.2.15, p. 555, the
    defining identity of Q_nu(x) when the segment phi_nu([0, 1], x)
    lies in V. *)
Lemma regularity_q2_QE (x : X) (s : H) :
  (forall r, 0 <= r <= 1 -> V (regularity_segment x r)) ->
  Q (regularity_q2_Q x) s = segment_average (fun r =>
    regularity_second V G ((0, 0), s)
      ((e i, difference_quotient f i t x), 0) (regularity_segment x r)).
Proof.
move=> hseg; rewrite /regularity_q2_Q regularity_hom_ofE //.
apply: regularity_second_average_linear_l.
  exact: regularity_hom_slot_linear.
by move=> w; exact: regularity_second_segment_regular.
Qed.
End Values.
End RegularityQ2Maps.
