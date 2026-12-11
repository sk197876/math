(** Federer (1969), 5.2.11, pp. 547-548: for a strongly elliptic Y
    with ellipticity bound c and xi <> 0 the map S_xi is univalent,
    and the inverse S_xi^(-1) depends smoothly on xi:
    [xi |-> S_xi^(-1)] is of class infinity on the first symmetric
    power of R^m minus 0. This is needed for the kernel H_v of
    5.2.11(b), p. 548, to which 5.2.9 is applied. Here xi is the
    vector u with xi(x) = x . u, and
      S_u = sum_(i, i') u_i u_i' B_(i, i'),
    with B_(i, i') the linear maps
      B_(i, i')(y) = sum_(j, l) Y_(i, j; i', l) (y . v_j) v_l
    read off from the coordinate formula of S; so [u |-> S_u] is a
    polynomial map into the space of endomorphisms of R^k, and the
    inverse is of class infinity by 3.1.11, p. 220. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals ring.
From Federer Require Import Hom TensorUP Bilinear GrassmannAbbreviations
  InnerProductUP InnerNormInequalities EuclideanInnerProduct
  CoordinateProjection InnerNorm HilbertFormCompactness FiniteCoordinates
  RealNormUP NormDifferentialUP NormOperatorNormUP ContinuousOperatorUP
  ContinuousMultilinearUP ContinuousMultilinearSealed
  ContinuousMultilinearNorm ContinuousMultilinearOne NormClassHigherUP
  NormRegularity NormRegularityOperations NormRegularityBilinear
  NormRegularityFiniteSum NormRegularityLinearMaps
  NormClassHigherOperatorInverseField EssentialKernelHigherDilation
  EuclideanCoordinateHom EuclideanCoordinateTopology EuclideanLinearMaps
  EuclideanRankOneInner SymmetricForms EllipticSystemForms
  EllipticSymbolOperator.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section SymbolInverse.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation e := (@coordinate_basis R m).
Local Notation v := (@coordinate_basis R k).
Local Notation dotX := (@euclidean_inner_product R m).
Local Notation dotY := (@euclidean_inner_product R k).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation N := (inner_norm hX).
Local Notation hN := (inner_norm_real_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation hNY := (inner_norm_real_norm hY).
Local Notation hR := (@scalar_absolute_value_norm R).
Local Notation punctured := (fun x : X => is_true (x != 0)).
Local Notation P := (@ContinuousMultilinear.space R 1 Y Y NY NY hNY hNY).
Local Notation hP := (@ContinuousMultilinear.laws R 1 Y Y NY NY hNY hNY).
Local Notation PN := (@ContinuousMultilinear.norm R 1 Y Y NY NY hNY hNY).
Local Notation ep := (continuous_multilinear_one_evaluation hP).
Local Notation hPN := (continuous_multilinear_norm_is_norm hNY hP).
Variable A : S_m H R^o 2.
Local Notation S := (elliptic_symbol A).

(** Source for [elliptic_symbol_block]: Federer 5.2.11, p. 547, the
    part B_(i, i')(y) = sum_(j, l) Y_(i, j; i', l) (y . v_j) v_l of the
    coordinate formula of S belonging to the pair (i, i'). *)
Definition elliptic_symbol_block_fun (i i' : 'I_m) (y : Y) : Y :=
  \sum_(j < k) \sum_(l < k)
    (elliptic_coefficient A i j i' l * dotY y (v j)) *: v l.

(** Source for [elliptic_symbol_block_linear]: Federer 5.2.11,
    p. 547. *)
Lemma elliptic_symbol_block_linear (i i' : 'I_m) :
  linear (elliptic_symbol_block_fun i i').
Proof.
move=> c y z; rewrite /elliptic_symbol_block_fun scaler_sumr -big_split.
apply: eq_bigr=> j _; rewrite scaler_sumr -big_split.
apply: eq_bigr=> l _ /=.
rewrite (bilDl (inner_bilinear hY)) (bilZl (inner_bilinear hY)).
by rewrite scalerA -scalerDl; congr (_ *: _); rewrite ?scalar_scaleE; ring.
Qed.

(** Source for [elliptic_symbol_block]: Federer 5.2.11, p. 547. *)
Definition elliptic_symbol_block (i i' : 'I_m) : Hom Y Y :=
  @HomMap R Y Y (elliptic_symbol_block_fun i i')
    (introT (asboolP _) (elliptic_symbol_block_linear i i')).

(** Source for [elliptic_symbol_decomposition]: Federer 5.2.11,
    p. 547: S_u = sum_(i, i') u_i u_i' B_(i, i'). *)
Lemma elliptic_symbol_decomposition (u : X) (y : Y) :
  S u y = \sum_(i < m) \sum_(i' < m)
    (u i * u i') *: elliptic_symbol_block i i' y.
Proof.
rewrite /elliptic_symbol /elliptic_symbol_core; apply: eq_bigr=> i _.
rewrite exchange_big /=; apply: eq_bigr=> i' _.
rewrite /= /elliptic_symbol_block_fun scaler_sumr; apply: eq_bigr=> j _.
rewrite scaler_sumr; apply: eq_bigr=> l _.
by rewrite (bilZl (inner_bilinear hY)) scalerA; congr (_ *: _);
  rewrite ?scalar_scaleE; ring.
Qed.

(** Source for [endomorphism_bounded]: every linear map of R^k is
    bounded, Federer 3.1.1, p. 211. *)
Lemma endomorphism_bounded (L : Hom Y Y) : norm_bounded_linear NY NY L.
Proof.
have [C [hC hb]] := @coordinate_hom_bounded R k Y NY hNY (fun i => L (v i)).
exists C; split=> // y.
have -> : L y = coordinate_hom (fun i => L (v i)) y.
  rewrite coordinate_homE -[in LHS](euclidean_coordinate_expansion y).
  by rewrite linear_sum; apply: eq_bigr=> i _; rewrite linearZ.
exact: hb.
Qed.

(** Source for [endomorphism_operator_space]: the one-linear maps
    form the space of continuous endomorphisms of R^k, Federer 3.1.11,
    p. 219. *)
Lemma endomorphism_operator_space : is_continuous_operator_space NY NY ep PN.
Proof. exact: continuous_multilinear_one_operator_space. Qed.

(** Source for [endomorphism_lift]: the element of that space
    representing a linear map, Federer 3.1.1, pp. 210-211. *)
Definition endomorphism_lift (L : Hom Y Y) : P :=
  projT1 (cid (continuous_operator_surjective endomorphism_operator_space
    (endomorphism_bounded L))).

(** Source for [endomorphism_liftE]: Federer 3.1.1, pp. 210-211. *)
Lemma endomorphism_liftE (L : Hom Y Y) : ep (endomorphism_lift L) = L.
Proof. by rewrite /endomorphism_lift; case: cid. Qed.

(** Source for [symbol_field]: Federer 5.2.11, p. 547, the map
    [u |-> S_u] into the space of endomorphisms of R^k. *)
Definition symbol_field (u : X) : P :=
  \sum_(i < m) \sum_(i' < m)
    (u i * u i') *: endomorphism_lift (elliptic_symbol_block i i').

(** Source for [symbol_field_evaluation]: Federer 5.2.11, p. 547. *)
Lemma symbol_field_evaluation (u : X) (y : Y) : ep (symbol_field u) y = S u y.
Proof.
rewrite elliptic_symbol_decomposition /symbol_field linear_sum hom_sumE.
apply: eq_bigr=> i _; rewrite linear_sum hom_sumE.
apply: eq_bigr=> i' _; rewrite linearZ hom_scaleE; congr (_ *: _).
exact: (congr1 (fun L : Hom Y Y => L y) (endomorphism_liftE _)).
Qed.

(** Source for [coordinate_functional]: the coordinate x_i = x . e_i
    of R^m, Federer 1.7.1, p. 28. *)
Definition coordinate_functional (i : 'I_m) : Hom X R^o.
Proof.
apply: (@HomMap R X R^o (fun x => dotX x (e i))).
apply/asboolP=> c x y.
change (dotX (c *: x + y) (e i) = c * dotX x (e i) + dotX y (e i)).
by rewrite (bilDl (inner_bilinear hX)) (bilZl (inner_bilinear hX)).
Defined.

(** Source for [coordinate_functionalE]: Federer 1.7.1, p. 28. *)
Lemma coordinate_functionalE (i : 'I_m) (x : X) :
  coordinate_functional i x = x i.
Proof. exact: euclidean_inner_basis. Qed.

(** Source for [coordinate_functional_class]: a bounded linear map is
    of class infinity, Federer 3.1.11, p. 221. *)
Lemma coordinate_functional_class (i : 'I_m) j :
  norm_class hN hR punctured (fun x : X => (x i : R^o)) j.
Proof.
have hc : norm_class hN hR punctured (coordinate_functional i) j.
  apply: norm_class_linear=> [x hx|].
    exact: (essential_kernel_punctured_interior hN hx).
  exists (N (e i)); split; first exact: inner_norm_nonnegative.
  move=> x; change (`|dotX x (e i)| <= N (e i) * N x).
  by rewrite mulrC; exact: inner_cauchy.
have hf : (fun x : X => (x i : R^o)) = coordinate_functional i.
  by apply: funext=> x; rewrite coordinate_functionalE.
by rewrite hf.
Qed.

(** Source for [symbol_field_class]: [u |-> S_u] is a polynomial map,
    hence of class infinity, Federer 3.1.11, p. 221. *)
Lemma symbol_field_class j : norm_class hN hPN punctured symbol_field j.
Proof.
have hint := essential_kernel_punctured_interior hN.
apply: norm_class_finite_sum=> // i.
apply: norm_class_finite_sum=> // i'.
apply: norm_class_scalar_product; last exact: norm_class_constant.
exact: (norm_class_scalar_product (coordinate_functional_class i j)
  (coordinate_functional_class i' j)).
Qed.

Variable c : R.
Hypothesis hc : is_strong_ellipticity_bound A c.

(** Source for [elliptic_symbol_kernel]: Federer 5.2.11, p. 547:
    c |u|^2 |y|^2 <= |S_u(y)| |y|, so S_u(y) = 0 implies y = 0 when
    u <> 0. *)
Lemma elliptic_symbol_kernel (u : X) (y : Y) : u != 0 -> S u y = 0 -> y = 0.
Proof.
move=> hu hS.
have [hlo hup] := federer_5_2_11_symbol_lower hc u y.
rewrite hS (real_seminorm_zero hNY.1) mul0r in hup.
have hc0 : 0 < c := hc.1.
have hNu : 0 < N u by rewrite (inner_norm_gt0 hX).
have hNy := inner_norm_nonnegative hY y.
have hz : c * N u ^+ 2 * NY y ^+ 2 = 0.
  apply/eqP; rewrite eq_le (le_trans hlo hup) /=.
  by rewrite !mulr_ge0 // ?ltW // exprn_ge0.
move: hz => /eqP; rewrite mulf_eq0 => /orP [h0|].
  by move: h0; rewrite mulf_eq0 gt_eqF //= expf_eq0 /= gt_eqF.
by rewrite expf_eq0 /= (inner_norm_eq0 hY) => /eqP.
Qed.

(** Source for [elliptic_symbol_inverse]: Federer 5.2.11, p. 547:
    S_u is univalent for u <> 0, hence a linear automorphism of R^k
    (1.3.4, p. 16). *)
Lemma elliptic_symbol_inverse (u : X) : u != 0 ->
  exists g : Hom Y Y, (forall y, g (S u y) = y) /\ (forall y, S u (g y) = y).
Proof.
move=> hu.
have hinj : injective (hom_as_linear (elliptic_symbol_hom A u)).
  move=> y z hyz.
  change (S u y = S u z) in hyz.
  apply/eqP; rewrite -subr_eq0; apply/eqP.
  apply: (elliptic_symbol_kernel hu).
  by rewrite -elliptic_symbol_homE linearB /= hyz subrr.
have [g [hgf hfg]] := euclidean_linear_inverse hinj.
by exists (hom_of_linear g); split=> y; [exact: hgf y|exact: hfg y].
Qed.

(** Source for [symbol_inverse_choice]: Federer 5.2.11, p. 547, a
    choice of the inverses S_u^(-1) for u <> 0. *)
Lemma symbol_inverse_choice : exists G : X -> P, forall u, u != 0 ->
  (forall y, ep (G u) (S u y) = y) /\ (forall y, S u (ep (G u) y) = y).
Proof.
have h u : exists z : P, u != 0 ->
    (forall y, ep z (S u y) = y) /\ (forall y, S u (ep z y) = y).
  case: (eqVneq u 0)=> [->|hu]; first by exists 0.
  have [g hg] := elliptic_symbol_inverse hu.
  by exists (endomorphism_lift g); rewrite endomorphism_liftE.
have [G hG] := choice h.
by exists G.
Qed.

(** Source for [symbol_inverse_class]: Federer 3.1.11, p. 220,
    applied to [u |-> S_u]: any field of inverses is of class
    infinity on R^m ~ {0}. *)
Lemma symbol_inverse_class (G : X -> P) : (forall u, u != 0 ->
    (forall y, ep (G u) (S u y) = y) /\ (forall y, S u (ep (G u) y) = y)) ->
  norm_class_all_orders hN hPN punctured G.
Proof.
move=> hG j.
pose V i := @ContinuousMultilinear.space R i X P N PN hN hPN.
pose ev i := @ContinuousMultilinear.evaluation R i X P N PN hN hPN.
pose VN i := @ContinuousMultilinear.norm R i X P N PN hN hPN.
pose hV i := @ContinuousMultilinear.laws R i X P N PN hN hPN.
have hInv (u : X) : u != 0 ->
    (forall y, ep (G u) (ep (symbol_field u) y) = y) /\
    (forall y, ep (symbol_field u) (ep (G u) y) = y).
  move=> hu; have [h1 h2] := hG u hu.
  by split=> y; rewrite symbol_field_evaluation ?h1 ?h2.
exact: (@norm_class_higher_operator_inverse_field R X Y Y P P N NY NY
  hN hNY hNY ep PN ep PN endomorphism_operator_space
  endomorphism_operator_space V V ev VN ev VN hV hV punctured symbol_field
  G j hInv (symbol_field_class j)).
Qed.

(** Source for [evaluation_hom]: evaluation [z |-> z(y)] at a fixed
    vector, a bounded linear map, Federer 3.1.1, pp. 210-211. *)
Definition evaluation_hom (y : Y) : Hom P Y.
Proof.
apply: (@HomMap R P Y (fun z => ep z y)).
apply/asboolP=> a z w.
by rewrite linearP hom_addE hom_scaleE.
Defined.

(** Source for [evaluation_hom_bounded]: Federer 3.1.1, p. 210. *)
Lemma evaluation_hom_bounded (y : Y) :
  norm_bounded_linear PN NY (evaluation_hom y).
Proof.
exists (NY y); split; first exact: inner_norm_nonnegative.
move=> z; change (NY (ep z y) <= NY y * PN z); rewrite mulrC.
exact: (norm_operator_bound
  (continuous_operator_norm_laws endomorphism_operator_space z)).
Qed.

(** Source for [federer_5_2_11_symbol_inverse]: Federer 5.2.11, p. 547
    and p. 548: for u <> 0 the map S_u is univalent with inverse
    S_u^(-1), and [u |-> S_u^(-1)(y)] is of class infinity on
    R^m ~ {0} for every y in R^k. *)
Theorem federer_5_2_11_symbol_inverse :
  exists T : X -> Hom Y Y,
    (forall u, u != 0 -> forall y, T u (S u y) = y /\ S u (T u y) = y) /\
    forall y, norm_class_all_orders hN hNY punctured (fun u => T u y).
Proof.
have [G hG] := symbol_inverse_choice.
exists (fun u => ep (G u)); split.
  by move=> u hu y; have [h1 h2] := hG u hu; split.
move=> y j.
have h := norm_class_postcompose_linear hNY (evaluation_hom_bounded y)
  (symbol_inverse_class hG j).
exact: h.
Qed.
End SymbolInverse.
