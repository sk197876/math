(** Federer (1969), 3.1.11, pp. 219 and 223, and 1.7.9, p. 35, as used
    in MK2.tex rem:H:iterate (l. 2502) and in the proof of
    lem:ho:tower (l. 2740): comparison between the operator norm of
    D^p g (3.1.11, p. 219, erratum p. 4) and the ordered coordinate
    partials D_s g, size s = p.

    - [ho_multilinear_word_bound], [ho_multilinear_norm_words]: a
      continuous p linear map z on R^m satisfies
      |z| <= m^p sum_t |z(e_t(1), ..., e_t(p))|, the sum over all words t;
      [ho_multilinear_word_le_norm]: each word value is at most |z|.
    - [ho_jet_norm_partials], [ho_partial_le_jet_norm]: the same for
      z = D^p g(a) and the partials D_s g(a).
    - [ho_jet_holder_bound], [ho_jet_holder_partials]: Hölder bounds
      for D^p g from those of the partials, with the factor m^p;
      [ho_partial_holder_bound], [ho_partial_holder_le_jet]: the
      converse without factor.
    - [ho_jet_scaled_partials], [ho_partial_scaled_le_jet]: the
      corresponding inequalities for the scaled norm [ho_scaled_norm].
    The column bounds for Hom(R^m, R^k) are in RegularityHomColumns.v. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal topology.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct CoordinateProjection EuclideanCoordinateHom
  EuclideanCoordinateTopology
  EuclideanHomInnerCharts TensorFamilyUP FamilyUpdate Bilinear
  InnerProductUP InnerNorm InnerMetric HilbertFormCompactness RealNormUP
  NormMetric NormRegularity ContinuousMultilinearUP
  ContinuousMultilinearSealed ContinuousMultilinearNorm PartialFunctionUP
  PartialFunctionExtensionSealed NormIteratedPartial RealPower
  HolderConstant HolderConstantCalculus ClassOneWeakHarmonic
  RegularityStatement RegularityJetPartials RegularityJetRecursion
  RegularityHomColumns HoStatement.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HoJetPartials.
Variables (R : realType) (m : nat) (W : lmodType R) (C : W -> W -> R).
Hypothesis hC : is_inner_product C.
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NW := (inner_norm hC).
Local Notation GW := (inner_norm_real_norm hC).
Local Notation T := (inner_metric_space hX).
Local Notation TW := (inner_metric_space hC).
Local Notation Z := (fun j => @ContinuousMultilinear.space R j X W NX NW GX GW).
Local Notation ev :=
  (fun j => @ContinuousMultilinear.evaluation R j X W NX NW GX GW).
Local Notation ZN := (fun j => @ContinuousMultilinear.norm R j X W NX NW GX GW).
Local Notation hZ := (fun j => @ContinuousMultilinear.laws R j X W NX NW GX GW).
Local Notation JM := (fun j => real_norm_metric_space
  (continuous_multilinear_norm_is_norm GW (hZ j))).
Local Notation e := (@coordinate_basis R m).
Local Notation Dp := (regularity_partial hC).
Local Notation word t := [seq t l | l <- enum 'I__].
Local Notation fw p x i v := (@family_with p (fun=> X) x i v).

(** Source for [ho_coordinate_mass]: the sum of the absolute values
    of the coordinates of v with respect to the basis of 1.7.1, p. 28. *)
Definition ho_coordinate_mass (v : X) : R := \sum_(j < m) `|v j|.

(** Source for [ho_coordinate_mass_ge0]: nonnegativity of
    [ho_coordinate_mass]. *)
Lemma ho_coordinate_mass_ge0 v : 0 <= ho_coordinate_mass v.
Proof. by apply: sumr_ge0=> j _; exact: normr_ge0. Qed.

(** Source for [ho_coordinate_mass_basis]: the coordinates of e_j,
    Federer 1.7.1, p. 28. *)
Lemma ho_coordinate_mass_basis j : ho_coordinate_mass (e j) = 1.
Proof.
rewrite /ho_coordinate_mass (bigD1 j) //= big1=> [|l hl].
  by rewrite /coordinate_basis ffunE eqxx normr1 addr0.
by rewrite /coordinate_basis ffunE (negbTE hl) normr0.
Qed.

(** Source for [ho_basis_norm]: |e_j| = 1, Federer 1.7.1, p. 28. *)
Lemma ho_basis_norm (j : 'I_m) : NX (e j) = 1.
Proof.
apply: (inner_norm_value _ ler01).
rewrite euclidean_inner_basis.
by rewrite /coordinate_basis ffunE eqxx expr1n.
Qed.

(** Source for [ho_coordinate_mass_bound]: Cauchy's inequality,
    Federer 1.7.1, p. 28: sum_j |v_j| <= m |v|. *)
Lemma ho_coordinate_mass_bound v : ho_coordinate_mass v <= m%:R * NX v.
Proof.
apply: (@le_trans _ _ (\sum_(j < m) NX v)).
  apply: ler_sum=> j _.
  by have := euclidean_coordinate_bound v j; rewrite ho_basis_norm mulr1.
by rewrite sumr_const card_ord mulr_natl.
Qed.

(** Source for [ho_lin_sum]: Federer 1.1.1, p. 8: a linear map
    commutes with finite linear combinations. *)
Lemma ho_lin_sum (f : X -> W) (hf : linear f) n (a : 'I_n -> R)
    (v : 'I_n -> X) :
  f (\sum_(j < n) a j *: v j) = \sum_(j < n) a j *: f (v j).
Proof.
elim: n a v=> [|n IH] a v; first by rewrite !big_ord0 (lin0 hf).
by rewrite !big_ord_recr /= (linD hf) (linZ hf) IH.
Qed.

(** Source for [ho_multilinear_word_bound]: Federer 3.1.11, p. 219,
    and 1.1.1, p. 8: expanding each argument in the basis e,
    |z(u)| <= prod_l (sum_j |u_l j|) sum_t |z(e_t)|. *)
Lemma ho_multilinear_word_bound p (z : Z p) (u : {ffun 'I_p -> X}) :
  NW (ev p u z) <= (\prod_(l < p) ho_coordinate_mass (u l)) *
    \sum_(t : {ffun 'I_p -> 'I_m}) NW (ev p [ffun l => e (t l)] z).
Proof.
set S := \sum_(t : _) _.
have hN0 w : 0 <= NW w := real_seminorm_nonnegative GW.1 w.
have hS0 : 0 <= S by apply: sumr_ge0=> t _; exact: hN0.
have hml := continuous_multilinear_evaluation (hZ p) z.
suff hP : forall (s : seq 'I_p) (x : {ffun 'I_p -> X}),
    (forall i, i \notin s -> exists j, x i = e j) ->
    NW (ev p x z) <= (\prod_(l < p) ho_coordinate_mass (x l)) * S.
  by apply: (hP (enum 'I_p))=> i; rewrite mem_enum.
elim=> [|i s IH] x hx.
  have hx' l : exists j, x l = e j by apply: hx.
  pose t : {ffun 'I_p -> 'I_m} := [ffun l => proj1_sig (cid (hx' l))].
  have -> : x = [ffun l => e (t l)].
    by apply/ffunP=> l; rewrite !ffunE; exact: (proj2_sig (cid (hx' l))).
  rewrite big1 ?mul1r=> [|l _]; last by rewrite ffunE ho_coordinate_mass_basis.
  rewrite /S (bigD1 t) //= lerDl.
  by apply: sumr_ge0=> t' _; exact: hN0.
have hev : ev p x z =
    \sum_(j < m) x i j *: ev p (fw p x i (e j)) z.
  transitivity (ev p (fw p x i (\sum_(j < m) x i j *: e j)) z).
    by rewrite euclidean_coordinate_expansion family_with_id.
  exact: (ho_lin_sum (hml x i)).
pose P := \prod_(l < p | l != i) ho_coordinate_mass (x l).
have hj j : NW (ev p (fw p x i (e j)) z) <= P * S.
  have := IH (fw p x i (e j)).
  have hout : forall l, l \notin s ->
      exists j', fw p x i (e j) l = e j'.
    move=> l hl; case: (eqVneq i l)=> [<-|hil].
      by exists j; rewrite family_with_in.
    rewrite family_with_out //; apply: hx.
    by rewrite in_cons negb_or hl andbT eq_sym.
  move=> /(_ hout) h; apply: le_trans h _.
  rewrite (bigD1 i) //= family_with_in ho_coordinate_mass_basis mul1r.
  rewrite /P le_eqVlt; apply/orP; left; apply/eqP; congr (_ * _).
  by apply: eq_bigr=> l hl; rewrite family_with_out // eq_sym.
rewrite hev; apply: le_trans (real_seminorm_sum GW.1 _) _.
under eq_bigr do rewrite (real_seminorm_scale GW.1).
apply: (@le_trans _ _ (\sum_(j < m) `|x i j| * (P * S))).
  by apply: ler_sum=> j _; apply: ler_wpM2l=> //; exact: hj.
rewrite -big_distrl /= [in X in _ <= X](bigD1 i) //= -mulrA.
by [].
Qed.

(** Source for [ho_multilinear_norm_words]: Federer 3.1.11, p. 219
    (erratum p. 4): |z| <= m^p sum_t |z(e_t)|. *)
Lemma ho_multilinear_norm_words p (z : Z p) :
  ZN p z <= (m ^ p)%:R *
    \sum_(t : {ffun 'I_p -> 'I_m}) NW (ev p [ffun l => e (t l)] z).
Proof.
set S := \sum_(t : _) _.
have hS0 : 0 <= S.
  by apply: sumr_ge0=> t _; exact: real_seminorm_nonnegative GW.1 _.
apply: (multilinear_operator_least
  (continuous_multilinear_norm_laws (hZ p) z)).
  by apply: mulr_ge0=> //; exact: ler0n.
move=> u; apply: le_trans (ho_multilinear_word_bound z u) _.
have hc : \prod_(l < p) ho_coordinate_mass (u l) <=
    (m ^ p)%:R * \prod_(l < p) NX (u l).
  apply: (@le_trans _ _ (\prod_(l < p) (m%:R * NX (u l)))).
    apply: ler_prod=> l _; apply/andP; split.
      exact: ho_coordinate_mass_ge0.
    exact: ho_coordinate_mass_bound.
  by rewrite big_split /= prodr_const card_ord natrX.
rewrite [X in _ <= X]mulrAC; exact: (ler_wpM2r hS0 hc).
Qed.

(** Source for [ho_multilinear_word_le_norm]: Federer 3.1.11, p. 219:
    the coordinate vectors are unit vectors, so |z(e_t)| <= |z|. *)
Lemma ho_multilinear_word_le_norm p (z : Z p) (t : {ffun 'I_p -> 'I_m}) :
  NW (ev p [ffun l => e (t l)] z) <= ZN p z.
Proof.
apply: le_trans (multilinear_operator_bound
  (continuous_multilinear_norm_laws (hZ p) z) [ffun l => e (t l)]) _.
by rewrite big1 ?mulr1// => l _; rewrite ffunE ho_basis_norm.
Qed.

(** Source for [ho_jet_norm_partials]: Federer 3.1.11, pp. 219 and
    223, MK2 rem:H:iterate, l. 2502: |D^p g(a)| <= m^p sum_t |D_t g(a)|
    for g of class p on U and a in U. *)
Lemma ho_jet_norm_partials (U : set X) (g : X -> W) p a :
  norm_class GX GW U g p -> U a ->
  ZN p (regularity_jet hC U g p a) <= (m ^ p)%:R *
    \sum_(t : {ffun 'I_p -> 'I_m}) NW (Dp U g (word t) a).
Proof.
move=> hg ha.
under eq_bigr=> t _ do
  rewrite (@regularity_partial_word R m W C hC U g p t a hg ha).
exact: ho_multilinear_norm_words.
Qed.

(** Source for [ho_partial_le_jet_norm]: Federer 3.1.11, pp. 219 and
    223: |D_t g(a)| <= |D^p g(a)|. *)
Lemma ho_partial_le_jet_norm (U : set X) (g : X -> W) p a
    (t : {ffun 'I_p -> 'I_m}) :
  norm_class GX GW U g p -> U a ->
  NW (Dp U g (word t) a) <= ZN p (regularity_jet hC U g p a).
Proof.
move=> hg ha.
rewrite (@regularity_partial_word R m W C hC U g p t a hg ha).
exact: ho_multilinear_word_le_norm.
Qed.

(** Source for [ho_jet_difference_partials]: Federer 3.1.11,
    pp. 219 and 223: the estimate of [ho_jet_norm_partials] for the
    difference D^p g(a) - D^p g(b). *)
Lemma ho_jet_difference_partials (U : set X) (g : X -> W) p a b :
  norm_class GX GW U g p -> U a -> U b ->
  ZN p (regularity_jet hC U g p a - regularity_jet hC U g p b) <=
    (m ^ p)%:R * \sum_(t : {ffun 'I_p -> 'I_m})
      NW (Dp U g (word t) a - Dp U g (word t) b).
Proof.
move=> hg ha hb.
under eq_bigr=> t _ do
  rewrite (@regularity_partial_word R m W C hC U g p t a hg ha)
    (@regularity_partial_word R m W C hC U g p t b hg hb)
    -regularity_hom_valueB.
exact: ho_multilinear_norm_words.
Qed.

(** Source for [ho_partial_difference_le_jet]: Federer 3.1.11,
    pp. 219 and 223: |D_t g(a) - D_t g(b)| <= |D^p g(a) - D^p g(b)|. *)
Lemma ho_partial_difference_le_jet (U : set X) (g : X -> W) p a b
    (t : {ffun 'I_p -> 'I_m}) :
  norm_class GX GW U g p -> U a -> U b ->
  NW (Dp U g (word t) a - Dp U g (word t) b) <=
    ZN p (regularity_jet hC U g p a - regularity_jet hC U g p b).
Proof.
move=> hg ha hb.
rewrite (@regularity_partial_word R m W C hC U g p t a hg ha)
  (@regularity_partial_word R m W C hC U g p t b hg hb)
  -regularity_hom_valueB.
exact: ho_multilinear_word_le_norm.
Qed.

(** Source for [ho_jet_holder_bound]: Federer 5.2.1, p. 532, with
    3.1.11, p. 223, MK2 lem:ho:tower proof, l. 2740: Hölder bounds
    beta_t for the partials D_t g on K give the Hölder bound
    m^p sum_t beta_t for D^p g on K. *)
Lemma ho_jet_holder_bound (U K : set X) (g : X -> W) p delta
    (beta : {ffun 'I_p -> 'I_m} -> R) :
  norm_class GX GW U g p -> K `<=` U ->
  (forall t : {ffun 'I_p -> 'I_m}, is_holder_bound (K : set T)
    (Dp U g (word t) : T -> TW) delta (beta t)) ->
  is_holder_bound (K : set T) (regularity_jet hC U g p : T -> JM p) delta
    ((m ^ p)%:R * \sum_t beta t).
Proof.
move=> hg hK hb; split.
  apply: mulr_ge0; first exact: ler0n.
  by apply: sumr_ge0=> t _; exact: (hb t).1.
move=> x y hx hy.
rewrite real_norm_metric_distanceE.
apply: le_trans (ho_jet_difference_partials hg (hK x hx) (hK y hy)) _.
rewrite -mulrA; apply: ler_wpM2l; first exact: ler0n.
rewrite big_distrl /=; apply: ler_sum=> t _.
by have := (hb t).2 x y hx hy; rewrite inner_metric_distanceE.
Qed.

(** Source for [ho_jet_holder_partials]: Federer 5.2.1, p. 532, and
    3.1.11, p. 223: if all partials of order p have finite Hölder
    constants on K, then
    h_delta(D^p g|K) <= m^p sum_t h_delta(D_t g|K). *)
Lemma ho_jet_holder_partials (U K : set X) (g : X -> W) p delta :
  norm_class GX GW U g p -> K `<=` U ->
  (forall t : {ffun 'I_p -> 'I_m}, (holder_constant (K : set T)
    (Dp U g (word t) : T -> TW) delta < +oo)%E) ->
  (holder_constant (K : set T) (regularity_jet hC U g p : T -> JM p) delta
    <= ((m ^ p)%:R * \sum_(t : {ffun 'I_p -> 'I_m})
      fine (holder_constant (K : set T)
        (Dp U g (word t) : T -> TW) delta))%:E)%E.
Proof.
move=> hg hK hfin; apply: holder_constant_least_finite.
apply: ho_jet_holder_bound=> // t.
exact: (holder_constant_finite_value (hfin t)).1.
Qed.

(** Source for [ho_partial_holder_bound]: Federer 5.2.1, p. 532, and
    3.1.11, p. 223: a Hölder bound for D^p g on K is one for each
    partial D_t g of order p. *)
Lemma ho_partial_holder_bound (U K : set X) (g : X -> W) p delta c
    (t : {ffun 'I_p -> 'I_m}) :
  norm_class GX GW U g p -> K `<=` U ->
  is_holder_bound (K : set T) (regularity_jet hC U g p : T -> JM p) delta c ->
  is_holder_bound (K : set T) (Dp U g (word t) : T -> TW) delta c.
Proof.
move=> hg hK [hc hb]; split=> // x y hx hy.
rewrite inner_metric_distanceE.
apply: le_trans (ho_partial_difference_le_jet t hg (hK x hx) (hK y hy)) _.
by have := hb x y hx hy; rewrite real_norm_metric_distanceE.
Qed.

(** Source for [ho_partial_holder_le_jet]: Federer 5.2.1, p. 532:
    h_delta(D_t g|K) <= h_delta(D^p g|K). *)
Lemma ho_partial_holder_le_jet (U K : set X) (g : X -> W) p delta
    (t : {ffun 'I_p -> 'I_m}) :
  norm_class GX GW U g p -> K `<=` U ->
  (holder_constant (K : set T) (Dp U g (word t) : T -> TW) delta <=
    holder_constant (K : set T) (regularity_jet hC U g p : T -> JM p)
      delta)%E.
Proof.
move=> hg hK; apply: holder_constant_compare=> c.
exact: ho_partial_holder_bound.
Qed.

(** Source for [ho_jet_scaled_partials]: MK2 mr:H:cited, l. 2290, and
    rem:H:iterate, l. 2502: sup bounds a_t and Hölder bounds beta_t of
    the partials D_t g on K give
    |D^p g|_(oo,K) + s^delta h_delta(D^p g|K)
      <= m^p sum_t (a_t + s^delta beta_t). *)
Lemma ho_jet_scaled_partials (U K : set X) (g : X -> W) p (s delta : R)
    (a beta : {ffun 'I_p -> 'I_m} -> R) :
  norm_class GX GW U g p -> K `<=` U -> 0 <= s ->
  (forall (t : {ffun 'I_p -> 'I_m}) x, K x ->
    NW (Dp U g (word t) x) <= a t) ->
  (forall t : {ffun 'I_p -> 'I_m}, is_holder_bound (K : set T)
    (Dp U g (word t) : T -> TW) delta (beta t)) ->
  (@ho_scaled_norm R T (JM p) (ZN p)
    (regularity_jet hC U g p : T -> JM p) (K : set T) s delta <=
    ((m ^ p)%:R * \sum_t (a t + real_power s delta * beta t))%:E)%E.
Proof.
move=> hg hK hs ha hb.
have hp : 0 <= real_power s delta := real_power_nonnegative s delta.
have -> : (m ^ p)%:R * \sum_t (a t + real_power s delta * beta t) =
    (m ^ p)%:R * \sum_t a t +
    real_power s delta * ((m ^ p)%:R * \sum_t beta t).
  by rewrite big_split /= mulrDr -big_distrr /= mulrCA.
rewrite /ho_scaled_norm EFinD; apply: leeD.
  apply: ge_ereal_sup=> _ [x hx <-]; rewrite lee_fin.
  apply: le_trans (ho_jet_norm_partials hg (hK x hx)) _.
  by apply: ler_wpM2l; [exact: ler0n|apply: ler_sum=> t _; exact: ha].
rewrite EFinM; apply: lee_wpmul2l; first by rewrite lee_fin.
apply: holder_constant_least_finite.
exact: ho_jet_holder_bound.
Qed.

(** Source for [ho_partial_scaled_le_jet]: MK2 mr:H:cited, l. 2290:
    the scaled norm of D_t g on K is at most that of D^p g. *)
Lemma ho_partial_scaled_le_jet (U K : set X) (g : X -> W) p (s delta : R)
    (t : {ffun 'I_p -> 'I_m}) :
  norm_class GX GW U g p -> K `<=` U ->
  (@ho_scaled_norm R T TW NW (Dp U g (word t) : T -> TW) (K : set T)
    s delta <=
   @ho_scaled_norm R T (JM p) (ZN p)
    (regularity_jet hC U g p : T -> JM p) (K : set T) s delta)%E.
Proof.
move=> hg hK; rewrite /ho_scaled_norm; apply: leeD.
  apply: ge_ereal_sup=> _ [x hx <-].
  apply: le_ereal_sup_tmp.
  exists (ZN p (regularity_jet hC U g p x))%:E; first by exists x.
  by rewrite lee_fin; exact: ho_partial_le_jet_norm hg (hK x hx).
apply: lee_wpmul2l; first by rewrite lee_fin; exact: real_power_nonnegative.
exact: ho_partial_holder_le_jet.
Qed.
End HoJetPartials.
