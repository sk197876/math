(** Federer (1969), 5.2.11, p. 547: the linear map S associated with a
    form Y in the second symmetric power of Hom(R^m, R^k), k = n - m,
      S[((xi o psi) y)] . v = Y(xi y, psi v) + Y(psi y, xi v),
    its coordinate formula
      S(phi) = sum_i sum_j sum_k sum_l Y_(i,j;k,l) [phi(e_i, e_k) . v_j] v_l
    with Y_(i,j;k,l) = Y(X_i v_j, X_k v_l), and the symbol
      S_xi(y) = S[(xi o xi / 2) y],     S_xi(y) . v = Y(xi y, xi v).
    The covector xi in the first symmetric power of R^m is represented by
    the vector u with xi(x) = x . u, as in the formalisation of 5.2.9; the
    rank-one map xi y is [x |-> xi(x) y] = euclidean_rank_one_hom u y. The
    map S is defined by Federer's coordinate formula on the values
    phi(e_i, e_k); the file proves the characterising condition, its
    uniqueness for linear maps, and the symbol identities. *)
From mathcomp Require Import all_boot all_order all_algebra boolp reals
  constructive_ereal ring.
From Federer Require Import Hom TensorUP Bilinear GrassmannAbbreviations
  FiniteCoordinates EuclideanInnerProduct CoordinateProjection InnerProductUP
  InnerNorm InnerNormInequalities HilbertFormCompactness RealNormUP
  EuclideanCoordinateTopology EuclideanHomInnerCharts EuclideanRankOneInner
  EuclideanLinearMaps WordEvaluation SymmetricForms SymmetricFormWords
  SymmetricOperatorNorm EllipticSystemForms EllipticLegendreNecessity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section BilinearSums.
Variable K : fieldType.
Variables U V Z : lmodType K.
Variable b : U -> V -> Z.
Hypothesis hb : bilinear b.

(** Source for [bilinear_suml]: a bilinear function of a finite sum in
    its first argument, Federer 1.1.1, p. 8, used for the coordinate
    formula of 5.2.11, p. 547. *)
Lemma bilinear_suml (I : Type) (r : seq I) (P : pred I) (F : I -> U) y :
  b (\sum_(i <- r | P i) F i) y = \sum_(i <- r | P i) b (F i) y.
Proof.
elim/big_rec2: _ => [|i x z _ <-]; first exact: bil0l hb y.
exact: bilDl.
Qed.

(** Source for [bilinear_sumr]: a bilinear function of a finite sum in
    its second argument, Federer 1.1.1, p. 8, used for the coordinate
    formula of 5.2.11, p. 547. *)
Lemma bilinear_sumr (I : Type) (r : seq I) (P : pred I) (F : I -> V) x :
  b x (\sum_(i <- r | P i) F i) = \sum_(i <- r | P i) b x (F i).
Proof.
elim/big_rec2: _ => [|i y z _ <-]; first exact: bil0r hb x.
exact: bilDr.
Qed.
End BilinearSums.

(** Source for [hom_sumE]: evaluation of a finite sum of linear maps,
    Federer 1.1.1, p. 8, used in 5.2.11, p. 547. *)
Lemma hom_sumE (K : fieldType) (V W : lmodType K) (I : Type) (r : seq I)
    (P : pred I) (F : I -> Hom V W) x :
  (\sum_(i <- r | P i) F i) x = \sum_(i <- r | P i) F i x.
Proof.
elim/big_rec2: _ => [|i y z _ <-]; first exact: hom_zeroE.
exact: hom_addE.
Qed.

(** Source for [scalar_scaleE]: scalar multiplication on R is the
    product, Federer 1.1.1, p. 8. *)
Lemma scalar_scaleE (R : nzRingType) (a b : R) : a *: (b : R^o) = a * b.
Proof. by []. Qed.

Section TwoForms.
Variable K : fieldType.
Variables V W : lmodType K.

(** Source for [sform2_bilinear]: a symmetric two-form is bilinear in
    its two slots, Federer 1.10.1, p. 43. *)
Lemma sform2_bilinear (f : S_m V W 2) :
  bilinear (fun x y => f [tuple x; y]).
Proof.
have hw := sform_words_multilinear f.
have hE x y : sform_words f [:: x; y] = f [tuple x; y].
  exact: (sform_wordsE f [tuple x; y]).
split=> [y|x] c u w; rewrite -!hE.
- exact: (hw [::] [:: y] c u w).
- exact: (hw [:: x] [::] c u w).
Qed.

(** Source for [sform2_symmetric]: a symmetric two-form takes the same
    value after exchanging its slots, Federer 1.10.1, p. 43. *)
Lemma sform2_symmetric (f : S_m V W 2) x y :
  f [tuple x; y] = f [tuple y; x].
Proof.
apply: sform_tuple_symmetric.
change (is_true (perm_eq ([:: x] ++ [:: y]) ([:: y] ++ [:: x]))).
by rewrite (perm_catC [:: x] [:: y]) perm_refl.
Qed.

(** Source for [sform_sumE]: evaluation of a finite sum of symmetric
    forms, Federer 1.10.1, p. 43. *)
Lemma sform_sumE m (I : Type) (r : seq I) (P : pred I)
    (F : I -> S_m V W m) t :
  (\sum_(i <- r | P i) F i) t = \sum_(i <- r | P i) F i t.
Proof.
elim/big_rec2: _ => [|i y z _ <-]; first exact: sform_zeroE.
exact: sform_addE.
Qed.

Variable b : V -> V -> W.
Hypothesis hb : bilinear b.
Hypothesis hs : forall x y, b x y = b y x.

(** Source for [two_word]: the two argument slots of a symmetric form,
    Federer 1.10.1, p. 43, filled by the symmetric bilinear map b. *)
Local Definition two_word (s : seq V) : W :=
  if s is [:: x; y] then b x y else 0.

(** Source for [two_word_multilinear]: the two-slot function is
    multilinear, Federer 1.10.1, p. 43. *)
Local Lemma two_word_multilinear : multilinear_words two_word.
Proof.
move=> [|x [|y [|z s]]] [|p [|q t]] c u w //=;
  try by rewrite scaler0 add0r.
- exact: (hb.1 p c u w).
- exact: (hb.2 x c u w).
Qed.

(** Source for [two_word_symmetric]: exchanging the two slots preserves
    the value, Federer 1.10.1, p. 43. *)
Local Lemma two_word_symmetric s t :
  perm_eq s t -> two_word s = two_word t.
Proof.
move=> hP.
have hSize := perm_size hP.
case: s hP hSize=> [|u [|v [|w s]]] hP hSize;
  case: t hP hSize=> [|x [|y [|z t]]] hP hSize //=.
case: (eqVneq u x)=> [hux|hnux].
- subst x; have hT : perm_eq [:: v] [:: y] by move: hP; rewrite perm_cons.
  have hvy : v \in [:: y] by rewrite -(perm_mem hT) in_cons eqxx.
  by move: hvy; rewrite in_cons orbF=> /eqP ->.
- have huy : u = y.
    have hmem : u \in [:: x; y] by rewrite -(perm_mem hP) in_cons eqxx.
    move: hmem; rewrite !in_cons (negbTE hnux) orbF=> /eqP; exact.
  subst y.
  have hSwap : perm_eq [:: x; u] [:: u; x].
    change (is_true (perm_eq ([:: x] ++ [:: u]) ([:: u] ++ [:: x]))).
    by rewrite (perm_catC [:: x] [:: u]) perm_refl.
  have hP' := perm_trans hP hSwap.
  have hT : perm_eq [:: v] [:: x] by move: hP'; rewrite perm_cons.
  have hvx : v \in [:: x] by rewrite -(perm_mem hT) in_cons eqxx.
  move: hvx; rewrite in_cons orbF=> /eqP ->; exact: hs.
Qed.

(** Source for [two_form_of_bilinear]: a symmetric bilinear map is a
    symmetric two-form, Federer 1.10.1, pp. 43-44. *)
Definition two_form_of_bilinear : S_m V W 2 :=
  @sform_of_words K V W 2 two_word two_word_multilinear two_word_symmetric.

(** Source for [two_form_of_bilinearE]: the values of the two-form of
    a symmetric bilinear map, Federer 1.10.1, pp. 43-44. *)
Lemma two_form_of_bilinearE x y : two_form_of_bilinear [tuple x; y] = b x y.
Proof. by rewrite /two_form_of_bilinear sform_of_wordsE. Qed.
End TwoForms.

(** Source for [linear_fun_sum]: a linear map of a finite sum, Federer
    1.1.1, p. 8. *)
Lemma linear_fun_sum (K : fieldType) (U Z : lmodType K) (f : U -> Z)
    (hf : linear f) (I : Type) (r : seq I) (P : pred I) (F : I -> U) :
  f (\sum_(i <- r | P i) F i) = \sum_(i <- r | P i) f (F i).
Proof.
elim/big_rec2: _ => [|i x y _ <-]; first exact: lin0 hf.
exact: (linD hf (F i) _).
Qed.

Section SymbolOperator.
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
Local Notation r1 := (@euclidean_rank_one_hom R m k).
Variable A : S_m H R^o 2.
Local Notation a := (elliptic_form_value A).
Local Notation ha := (elliptic_form_symmetric_bilinear A).

(** Source for [elliptic_coefficient]: Federer 5.2.11, p. 547,
      Y_(i,j;k,l) = Y(X_i v_j, X_k v_l),
    where X_i v_j is the rank-one map [x |-> X_i(x) v_j]. *)
Definition elliptic_coefficient (i : 'I_m) (j : 'I_k) (i' : 'I_m)
    (l : 'I_k) : R :=
  a (r1 (e i) (v j)) (r1 (e i') (v l)).

(** Source for [elliptic_symbol_core]: Federer 5.2.11, p. 547, the
    coordinate formula of S, applied to the family p(i, k) = phi(e_i, e_k)
    of values of phi in the second symmetric power of (R^m, R^k). *)
Definition elliptic_symbol_core (p : 'I_m -> 'I_m -> Y) : Y :=
  \sum_(i < m) \sum_(j < k) \sum_(i' < m) \sum_(l < k)
    (elliptic_coefficient i j i' l * dotY (p i i') (v j)) *: v l.

(** Source for [elliptic_symbol_operator]: Federer 5.2.11, p. 547, the
    linear map S from the second symmetric power of (R^m, R^k) to R^k,
      S(phi) = sum_i sum_j sum_k sum_l Y_(i,j;k,l) [phi(e_i, e_k) . v_j] v_l.
*)
Definition elliptic_symbol_operator (phi : S_m X Y 2) : Y :=
  elliptic_symbol_core (fun i i' => phi [tuple e i; e i']).

(** Source for [elliptic_symbol_core_linear]: the coordinate formula of
    Federer 5.2.11, p. 547, is linear in the family of values. *)
Lemma elliptic_symbol_core_linear (c : R) (p q : 'I_m -> 'I_m -> Y) :
  elliptic_symbol_core (fun i i' => c *: p i i' + q i i') =
  c *: elliptic_symbol_core p + elliptic_symbol_core q.
Proof.
rewrite /elliptic_symbol_core scaler_sumr -big_split; apply: eq_bigr=> i _.
rewrite scaler_sumr -big_split; apply: eq_bigr=> j _.
rewrite scaler_sumr -big_split; apply: eq_bigr=> i' _.
rewrite scaler_sumr -big_split; apply: eq_bigr=> l _.
rewrite (bilDl (inner_bilinear hY)) (bilZl (inner_bilinear hY)).
rewrite scalerA; apply: (etrans _ (scalerDl _ _ _)); congr (_ *: _).
rewrite scalar_scaleE; ring.
Qed.

(** Source for [elliptic_symbol_operator_linear]: S is linear, Federer
    5.2.11, p. 547. *)
Lemma elliptic_symbol_operator_linear : linear elliptic_symbol_operator.
Proof.
move=> c phi psi; rewrite /elliptic_symbol_operator.
by rewrite -elliptic_symbol_core_linear.
Qed.

(** Source for [elliptic_symbol_core_pairing]: the pairing of the
    coordinate formula of Federer 5.2.11, p. 547, with w. *)
Lemma elliptic_symbol_core_pairing (p : 'I_m -> 'I_m -> Y) (w : Y) :
  dotY (elliptic_symbol_core p) w =
  \sum_(i < m) \sum_(j < k) \sum_(i' < m) \sum_(l < k)
    elliptic_coefficient i j i' l * (p i i' j * w l).
Proof.
rewrite /elliptic_symbol_core (bilinear_suml (inner_bilinear hY)).
apply: eq_bigr=> i _; rewrite (bilinear_suml (inner_bilinear hY)).
apply: eq_bigr=> j _; rewrite (bilinear_suml (inner_bilinear hY)).
apply: eq_bigr=> i' _; rewrite (bilinear_suml (inner_bilinear hY)).
apply: eq_bigr=> l _; rewrite (bilZl (inner_bilinear hY)).
rewrite euclidean_inner_basis (inner_symmetric hY) euclidean_inner_basis.
by rewrite scalar_scaleE mulrA.
Qed.

(** Source for [rank_one_expansion]: the rank-one map xi y of Federer
    5.2.11, p. 547, in terms of the maps X_i v_j. *)
Lemma rank_one_expansion (u : X) (y : Y) :
  r1 u y = \sum_(i < m) \sum_(j < k) (u i * y j) *: r1 (e i) (v j).
Proof.
apply: hom_ext=> x; rewrite hom_sumE.
change (dotX x u *: y = \sum_i (\sum_j (u i * y j) *: r1 (e i) (v j)) x).
under eq_bigr do rewrite hom_sumE.
have hx : dotX x u = \sum_i x i * u i by [].
have hEntry i j : ((u i * y j) *: r1 (e i) (v j)) x =
    (x i * u i) *: (y j *: v j).
  rewrite hom_scaleE.
  change ((u i * y j) *: (dotX x (e i) *: v j) = (x i * u i) *: (y j *: v j)).
  by rewrite euclidean_inner_basis !scalerA; congr (_ *: _); ring.
under eq_bigr do under eq_bigr do rewrite hEntry.
under eq_bigr do rewrite -scaler_sumr euclidean_coordinate_expansion.
by rewrite hx scaler_suml.
Qed.

(** Source for [rank_one_form_expansion]: Federer 5.2.11, p. 547. By the
    bilinearity of Y,
      Y(xi y, psi w) = sum_i sum_j sum_k sum_l Y_(i,j;k,l) xi_i y_j psi_k w_l.
*)
Lemma rank_one_form_expansion (u u' : X) (y w : Y) :
  a (r1 u y) (r1 u' w) =
  \sum_(i < m) \sum_(j < k) \sum_(i' < m) \sum_(l < k)
    elliptic_coefficient i j i' l * ((u i * u' i' * y j) * w l).
Proof.
rewrite (rank_one_expansion u y) (rank_one_expansion u' w).
rewrite (bilinear_suml ha.1); apply: eq_bigr=> i _.
rewrite (bilinear_suml ha.1); apply: eq_bigr=> j _.
rewrite (bilZl ha.1) (bilinear_sumr ha.1) scaler_sumr; apply: eq_bigr=> i' _.
rewrite (bilinear_sumr ha.1) scaler_sumr; apply: eq_bigr=> l _.
rewrite (bilZr ha.1) /elliptic_coefficient !scalar_scaleE.
ring.
Qed.

(** Source for [symmetric_product_value]: the value at (s, t) of the
    element (xi o psi) y of the second symmetric power of (R^m, R^k) in
    Federer 5.2.11, p. 547, (xi o psi)(s, t) = xi(s) psi(t) + psi(s) xi(t),
    Federer 1.9.1, p. 40. *)
Definition symmetric_product_value (u u' : X) (y : Y) (s t : X) : Y :=
  (dotX s u * dotX t u' + dotX s u' * dotX t u) *: y.

(** Source for [elliptic_symbol_characterization]: Federer 5.2.11,
    p. 547, the condition characterising S:
      S[(xi o psi) y] . w = Y(xi y, psi w) + Y(psi y, xi w)
    for every phi in the second symmetric power with the values of
    (xi o psi) y. *)
Theorem elliptic_symbol_characterization (u u' : X) (y w : Y)
    (phi : S_m X Y 2) :
  (forall s t, phi [tuple s; t] = symmetric_product_value u u' y s t) ->
  dotY (elliptic_symbol_operator phi) w = a (r1 u y) (r1 u' w) +
    a (r1 u' y) (r1 u w).
Proof.
move=> hphi; rewrite /elliptic_symbol_operator elliptic_symbol_core_pairing.
rewrite !rank_one_form_expansion -!big_split; apply: eq_bigr=> i _.
rewrite -!big_split; apply: eq_bigr=> j _.
rewrite -!big_split; apply: eq_bigr=> i' _.
rewrite -!big_split; apply: eq_bigr=> l _.
rewrite hphi /symmetric_product_value ffunE.
rewrite !(inner_symmetric hX (e _)) !euclidean_inner_basis.
change (elliptic_coefficient i j i' l *
    ((u i * u' i' + u' i * u i') * y j * w l) =
  elliptic_coefficient i j i' l * (u i * u' i' * y j * w l) +
  elliptic_coefficient i j i' l * (u' i * u i' * y j * w l)).
ring.
Qed.

(** Source for [symmetric_product_value_bilinear]: the element
    (xi o psi) y of Federer 5.2.11, p. 547, is bilinear in its two
    arguments, Federer 1.9.1, p. 40. *)
Lemma symmetric_product_value_bilinear (u u' : X) (y : Y) :
  bilinear (symmetric_product_value u u' y).
Proof.
rewrite /symmetric_product_value.
split=> [t|s] c x z.
- rewrite !(bilDl (inner_bilinear hX)) !(bilZl (inner_bilinear hX)).
  rewrite scalerA -scalerDl; congr (_ *: _); rewrite !scalar_scaleE; ring.
- rewrite !(bilDl (inner_bilinear hX)) !(bilZl (inner_bilinear hX)).
  rewrite scalerA -scalerDl; congr (_ *: _); rewrite !scalar_scaleE; ring.
Qed.

(** Source for [symmetric_product_value_symmetric]: (xi o psi) y is
    symmetric, Federer 1.9.1, p. 40. *)
Lemma symmetric_product_value_symmetric (u u' : X) (y : Y) s t :
  symmetric_product_value u u' y s t = symmetric_product_value u u' y t s.
Proof. by rewrite /symmetric_product_value; congr (_ *: _); ring. Qed.

(** Source for [symmetric_product_form]: the element (xi o psi) y of
    the second symmetric power of (R^m, R^k), Federer 5.2.11, p. 547. *)
Definition symmetric_product_form (u u' : X) (y : Y) : S_m X Y 2 :=
  two_form_of_bilinear (symmetric_product_value_bilinear u u' y)
    (symmetric_product_value_symmetric u u' y).

(** Source for [symmetric_product_formE]: the values of (xi o psi) y,
    Federer 5.2.11, p. 547. *)
Lemma symmetric_product_formE (u u' : X) (y : Y) s t :
  symmetric_product_form u u' y [tuple s; t] =
  symmetric_product_value u u' y s t.
Proof. exact: two_form_of_bilinearE. Qed.

(** Source for [federer_5_2_11_characterization]: Federer 5.2.11,
    p. 547,
      S[(xi o psi) y] . w = Y(xi y, psi w) + Y(psi y, xi w)
    for xi, psi in the first symmetric power of R^m and y, w in R^k. *)
Theorem federer_5_2_11_characterization (u u' : X) (y w : Y) :
  dotY (elliptic_symbol_operator (symmetric_product_form u u' y)) w =
  a (r1 u y) (r1 u' w) + a (r1 u' y) (r1 u w).
Proof.
apply: elliptic_symbol_characterization=> s t.
exact: symmetric_product_formE.
Qed.

(** Source for [sform2_suml]: Federer 1.10.1, p. 43. *)
Lemma sform2_suml (f : S_m X Y 2) (I : Type) (r : seq I) (P : pred I)
    (F : I -> X) t :
  f [tuple \sum_(i <- r | P i) F i; t] = \sum_(i <- r | P i) f [tuple F i; t].
Proof. exact: (bilinear_suml (sform2_bilinear f)). Qed.

(** Source for [sform2_sumr]: Federer 1.10.1, p. 43. *)
Lemma sform2_sumr (f : S_m X Y 2) (I : Type) (r : seq I) (P : pred I)
    (F : I -> X) s :
  f [tuple s; \sum_(i <- r | P i) F i] = \sum_(i <- r | P i) f [tuple s; F i].
Proof. exact: (bilinear_sumr (sform2_bilinear f)). Qed.

(** Source for [sform2_scalel]: Federer 1.10.1, p. 43. *)
Lemma sform2_scalel (f : S_m X Y 2) (c : R) s t :
  f [tuple c *: s; t] = c *: f [tuple s; t].
Proof. exact: (bilZl (sform2_bilinear f)). Qed.

(** Source for [sform2_scaler]: Federer 1.10.1, p. 43. *)
Lemma sform2_scaler (f : S_m X Y 2) (c : R) s t :
  f [tuple s; c *: t] = c *: f [tuple s; t].
Proof. exact: (bilZr (sform2_bilinear f)). Qed.

(** Source for [sform2_euclidean_expansion]: a member phi of the second
    symmetric power of (R^m, R^k) is determined by the values
    phi(e_i, e_k), Federer 1.10.1, p. 43, as used in the coordinate
    formula of 5.2.11, p. 547. *)
Lemma sform2_euclidean_expansion (f : S_m X Y 2) s t :
  f [tuple s; t] =
  \sum_(i < m) \sum_(i' < m) (s i * t i') *: f [tuple e i; e i'].
Proof.
have -> : f [tuple s; t] =
    f [tuple \sum_i s i *: e i; \sum_i t i *: e i].
  by rewrite !euclidean_coordinate_expansion.
rewrite sform2_suml; apply: eq_bigr=> i _.
rewrite sform2_scalel sform2_sumr scaler_sumr; apply: eq_bigr=> i' _.
by rewrite sform2_scaler scalerA.
Qed.

(** Source for [euclidean_pairing_ext]: vectors of R^k with equal
    inner products with every w are equal, Federer 1.7.1, p. 28. *)
Lemma euclidean_pairing_ext (x z : Y) :
  (forall w, dotY x w = dotY z w) -> x = z.
Proof.
move=> h; apply/ffunP=> l.
by rewrite -!(euclidean_inner_basis _ l) h.
Qed.

(** Source for [sform2_rank_one_decomposition]: Federer 5.2.11, p. 547.
    Every phi in the second symmetric power of (R^m, R^k) is the sum of
    the elements (e_i o e_k / 2)[phi(e_i, e_k) . v_j] v_j, Federer 1.9.1,
    p. 40. *)
Lemma sform2_rank_one_decomposition (f : S_m X Y 2) :
  f = \sum_(i < m) \sum_(i' < m) \sum_(j < k)
        (2^-1 * f [tuple e i; e i'] j) *:
          symmetric_product_form (e i) (e i') (v j).
Proof.
apply: sform_ext=> tt.
case: tt / tupleP=> s tt; case: tt / tupleP=> t tt; rewrite (tuple0 tt).
change (f [tuple s; t] = (\sum_(i < m) \sum_(i' < m) \sum_(j < k)
  (2^-1 * f [tuple e i; e i'] j) *:
    symmetric_product_form (e i) (e i') (v j)) [tuple s; t]).
rewrite sform_sumE.
have hInner i : (\sum_(i' < m) \sum_(j < k)
    (2^-1 * f [tuple e i; e i'] j) *:
      symmetric_product_form (e i) (e i') (v j)) [tuple s; t] =
  \sum_(i' < m) (2^-1 * (s i * t i' + s i' * t i)) *: f [tuple e i; e i'].
  rewrite sform_sumE; apply: eq_bigr=> i'' _.
  rewrite sform_sumE.
  under eq_bigr=> j _ do rewrite sform_scaleE symmetric_product_formE
    /symmetric_product_value !euclidean_inner_basis scalerA.
  rewrite -[in RHS](euclidean_coordinate_expansion (f [tuple e i; e i''])).
  rewrite scaler_sumr; apply: eq_bigr=> j _.
  rewrite scalerA; congr (_ *: _); rewrite ?scalar_scaleE; ring.
under eq_bigr=> i _ do rewrite hInner.
have hSplit i i' : (2^-1 * (s i * t i' + s i' * t i)) *: f [tuple e i; e i'] =
    2^-1 *: ((s i * t i') *: f [tuple e i; e i']) +
    2^-1 *: ((s i' * t i) *: f [tuple e i; e i']).
  by rewrite !scalerA -scalerDl mulrDr.
under eq_bigr=> i _ do under eq_bigr=> i' _ do rewrite hSplit.
under eq_bigr=> i _ do rewrite big_split /= -!scaler_sumr.
rewrite big_split /= -!scaler_sumr.
have hSwap : \sum_(i < m) \sum_(i' < m) (s i' * t i) *: f [tuple e i; e i'] =
    \sum_(i < m) \sum_(i' < m) (s i * t i') *: f [tuple e i; e i'].
  rewrite exchange_big /=; apply: eq_bigr=> i _; apply: eq_bigr=> i' _.
  by rewrite sform2_symmetric.
rewrite hSwap -scalerDl -(sform2_euclidean_expansion f s t).
have h2 : (2^-1 + 2^-1 : R) = 1.
  by field.
by rewrite h2 scale1r.
Qed.

(** Source for [symbol_operator_condition_pairing]: Federer 5.2.11,
    p. 547. A linear map T satisfying the characterising condition has
    the same pairings as S on every phi. *)
Lemma symbol_operator_condition_pairing (T : S_m X Y 2 -> Y) :
  linear T ->
  (forall (u u' : X) (y w : Y),
    dotY (T (symmetric_product_form u u' y)) w =
    a (r1 u y) (r1 u' w) + a (r1 u' y) (r1 u w)) ->
  forall phi w, dotY (T phi) w =
    \sum_(i < m) \sum_(i' < m) \sum_(j < k)
      (2^-1 * phi [tuple e i; e i'] j) *
        (a (r1 (e i) (v j)) (r1 (e i') w) + a (r1 (e i') (v j)) (r1 (e i) w)).
Proof.
move=> hT hC phi w.
rewrite {1}(sform2_rank_one_decomposition phi).
rewrite (linear_fun_sum hT) (bilinear_suml (inner_bilinear hY)).
apply: eq_bigr=> i _.
rewrite (linear_fun_sum hT) (bilinear_suml (inner_bilinear hY)).
apply: eq_bigr=> i' _.
rewrite (linear_fun_sum hT) (bilinear_suml (inner_bilinear hY)).
apply: eq_bigr=> j _.
by rewrite (linZ hT) (bilZl (inner_bilinear hY)) hC.
Qed.

(** Source for [federer_5_2_11_unique]: Federer 5.2.11, p. 547, "the
    linear map S characterized by the condition": a linear map T on
    the second symmetric power of (R^m, R^k) satisfying the condition
    for all xi, psi, y, v equals S. *)
Theorem federer_5_2_11_unique (T : S_m X Y 2 -> Y) :
  linear T ->
  (forall (u u' : X) (y w : Y),
    dotY (T (symmetric_product_form u u' y)) w =
    a (r1 u y) (r1 u' w) + a (r1 u' y) (r1 u w)) ->
  forall phi, T phi = elliptic_symbol_operator phi.
Proof.
move=> hT hC phi; apply: euclidean_pairing_ext=> w.
rewrite (symbol_operator_condition_pairing hT hC).
rewrite (symbol_operator_condition_pairing elliptic_symbol_operator_linear)//.
exact: federer_5_2_11_characterization.
Qed.

(** Source for [elliptic_symbol]: Federer 5.2.11, p. 547, the symbol
      S_xi(y) = S[(xi o xi / 2) y]      for y in R^k,
    in the coordinate formula of S. *)
Definition elliptic_symbol (u : X) (y : Y) : Y :=
  elliptic_symbol_core (fun i i' => (u i * u i') *: y).

(** Source for [elliptic_symbol_pairing]: Federer 5.2.11, p. 547,
    S_xi(y) . w = Y(xi y, xi w). *)
Lemma elliptic_symbol_pairing (u : X) (y w : Y) :
  dotY (elliptic_symbol u y) w = a (r1 u y) (r1 u w).
Proof.
rewrite /elliptic_symbol elliptic_symbol_core_pairing rank_one_form_expansion.
apply: eq_bigr=> i _; apply: eq_bigr=> j _.
apply: eq_bigr=> i' _; apply: eq_bigr=> l _.
by rewrite ffunE scalar_scaleE.
Qed.

(** Source for [elliptic_symbol_operator_half]: Federer 5.2.11, p. 547,
    S_xi(y) = S[(xi o xi / 2) y], where (xi o xi / 2)(s, t) = xi(s) xi(t). *)
Lemma elliptic_symbol_operator_half (u : X) (y : Y) (phi : S_m X Y 2) :
  (forall s t, phi [tuple s; t] = (dotX s u * dotX t u) *: y) ->
  elliptic_symbol_operator phi = elliptic_symbol u y.
Proof.
move=> h; rewrite /elliptic_symbol_operator /elliptic_symbol.
congr elliptic_symbol_core; apply: funext=> i; apply: funext=> i'.
by rewrite h !(inner_symmetric hX (e _)) !euclidean_inner_basis.
Qed.

(** Source for [federer_5_2_11_symbol]: Federer 5.2.11, p. 547,
    S_xi(y) = S[(xi o xi / 2) y] with (xi o xi / 2) y the element
    (xi o xi)(y / 2). *)
Theorem federer_5_2_11_symbol (u : X) (y : Y) :
  elliptic_symbol u y =
  elliptic_symbol_operator (symmetric_product_form u u (2^-1 *: y)).
Proof.
symmetry; apply: elliptic_symbol_operator_half=> s t.
rewrite symmetric_product_formE /symmetric_product_value scalerA.
by congr (_ *: _); field.
Qed.

(** Source for [elliptic_symbol_linear]: S_xi is linear, Federer 5.2.11,
    p. 547. *)
Lemma elliptic_symbol_linear (u : X) : linear (elliptic_symbol u).
Proof.
move=> c y y'; rewrite /elliptic_symbol -elliptic_symbol_core_linear.
congr elliptic_symbol_core; apply: funext=> i; apply: funext=> i'.
by rewrite scalerDr !scalerA mulrC.
Qed.

(** Source for [elliptic_symbol_hom]: the linear function
    S_xi : R^k -> R^k of Federer 5.2.11, p. 547. *)
Definition elliptic_symbol_hom (u : X) : Hom Y Y :=
  @HomMap R Y Y (elliptic_symbol u)
    (introT (asboolP _) (elliptic_symbol_linear u)).

(** Source for [elliptic_symbol_homE]: Federer 5.2.11, p. 547. *)
Lemma elliptic_symbol_homE (u : X) (y : Y) :
  elliptic_symbol_hom u y = elliptic_symbol u y.
Proof. by []. Qed.

(** Source for [rank_one_scale]: (t xi) y = t (xi y), Federer 5.2.11,
    p. 547. *)
Lemma rank_one_scale (t : R) (u : X) (y : Y) :
  r1 (t *: u) y = t *: r1 u y.
Proof.
apply: hom_ext=> x; rewrite hom_scaleE.
change (dotX x (t *: u) *: y = t *: (dotX x u *: y)).
by rewrite (bilZr (inner_bilinear hX)) scalerA.
Qed.

(** Source for [federer_5_2_11_symbol_homogeneous]: Federer 5.2.11,
    p. 547, the symbol is homogeneous of degree 2,
    S_(t xi) = t^2 S_xi. *)
Theorem federer_5_2_11_symbol_homogeneous (t : R) (u : X) (y : Y) :
  elliptic_symbol (t *: u) y = t ^+ 2 *: elliptic_symbol u y.
Proof.
apply: euclidean_pairing_ext=> w.
rewrite elliptic_symbol_pairing (bilZl (inner_bilinear hY)).
rewrite elliptic_symbol_pairing !rank_one_scale (bilZl ha.1) (bilZr ha.1).
by rewrite !scalar_scaleE mulrA expr2.
Qed.

Section SymbolBounds.
Variables M c : R.
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NH := (inner_norm hH).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Hypothesis hM : (symmetric_operator_norm (inner_norm_real_norm hH).1
  (fun r : R^o => (`|r|)%R) A <= M%:E)%E.
Hypothesis hc : is_strong_ellipticity_bound A c.

(** Source for [rank_one_norm]: |xi y| = |xi| |y| for the Hilbert norm
    of Hom(R^m, R^k), Federer 1.7.9, p. 35, used in 5.2.11, p. 547. *)
Lemma rank_one_norm (u : X) (y : Y) : NH (r1 u y) = NX u * NY y.
Proof.
apply: inner_norm_value; first by rewrite mulr_ge0 // inner_norm_nonnegative.
by rewrite exprMn !inner_norm_sqr euclidean_rank_one_inner_pairing.
Qed.

(** Source for [federer_5_2_11_symbol_upper]: Federer 5.2.11, p. 547,
    S_xi(y) . v = Y(xi y, xi v) <= M |xi|^2 |y| |v|. *)
Theorem federer_5_2_11_symbol_upper (u : X) (y w : Y) :
  dotY (elliptic_symbol u y) w <= M * NX u ^+ 2 * NY y * NY w.
Proof.
rewrite elliptic_symbol_pairing.
have -> : M * NX u ^+ 2 * NY y * NY w = M * (NX u * NY y) * (NX u * NY w).
  by rewrite expr2; ring.
rewrite -!rank_one_norm.
apply: le_trans (ler_norm _) _.
exact: elliptic_form_value_bound hM _ _.
Qed.

(** Source for [federer_5_2_11_symbol_lower]: Federer 5.2.11, p. 547,
    |S_xi(y)| |y| >= Y(xi y, xi y) >= c |xi|^2 |y|^2. *)
Theorem federer_5_2_11_symbol_lower (u : X) (y : Y) :
  c * NX u ^+ 2 * NY y ^+ 2 <= a (r1 u y) (r1 u y) /\
  a (r1 u y) (r1 u y) <= NY (elliptic_symbol u y) * NY y.
Proof.
split; first exact: elliptic_legendre_necessity hc u y.
rewrite -elliptic_symbol_pairing; exact: inner_cauchy_upper.
Qed.

(** Source for [elliptic_symbol_unit_zero]: Federer 5.2.11, p. 547.
    If |xi| = 1 and S_xi(y) = 0, then y = 0. *)
Lemma elliptic_symbol_unit_zero (u : X) (y : Y) :
  NX u = 1 -> elliptic_symbol u y = 0 -> y = 0.
Proof.
move=> hu hy; have [hl hr] := federer_5_2_11_symbol_lower u y.
have h := le_trans hl hr.
rewrite hy inner_norm0 mul0r hu expr1n mulr1 in h.
have hc0 := hc.1.
have hs : inner_norm hY y ^+ 2 <= 0 by rewrite -(pmulr_rle0 _ hc0).
apply/eqP; rewrite -(inner_norm_eq0 hY) -sqrf_eq0 eq_le hs sqr_ge0.
by [].
Qed.

(** Source for [federer_5_2_11_symbol_unit]: Federer 5.2.11, p. 547,
    |xi| = 1 implies ||S_xi|| <= M, S_xi is univalent and
    ||S_xi^(-1)|| <= c^(-1). *)
Theorem federer_5_2_11_symbol_unit (u : X) : NX u = 1 ->
  (forall y, NY (elliptic_symbol u y) <= M * NY y) /\
  injective (elliptic_symbol u) /\
  exists g : Hom Y Y,
    (forall y, g (elliptic_symbol u y) = y) /\
    (forall y, elliptic_symbol u (g y) = y) /\
    (forall y, NY (g y) <= c^-1 * NY y).
Proof.
move=> hu.
have hlin := elliptic_symbol_linear u.
have hinj : injective (elliptic_symbol u).
  move=> y y' h; apply/eqP; rewrite -subr_eq0; apply/eqP.
  by apply: (elliptic_symbol_unit_zero hu); rewrite (linB hlin) h subrr.
have hc0 := hc.1.
split.
  move=> y; case: (eqVneq (elliptic_symbol u y) 0)=> [h0|hn].
    by rewrite h0 (elliptic_symbol_unit_zero hu h0) !inner_norm0 mulr0.
  have hpos : 0 < NY (elliptic_symbol u y) by rewrite inner_norm_gt0.
  have h := federer_5_2_11_symbol_upper u y (elliptic_symbol u y).
  rewrite -(inner_norm_sqr hY) hu expr1n mulr1 expr2 in h.
  by rewrite -(ler_pM2r hpos).
split=> //.
have [g [hgf hfg]] := @euclidean_linear_inverse R k
  (hom_as_linear (elliptic_symbol_hom u)) hinj.
exists (hom_of_linear g); split.
  by move=> y; rewrite hom_of_linearE; exact: hgf.
split; first by move=> y; rewrite hom_of_linearE; exact: hfg.
move=> y; rewrite hom_of_linearE; set x := g y.
have hx : elliptic_symbol u x = y by exact: hfg.
have [hl hr] := federer_5_2_11_symbol_lower u x.
have h := le_trans hl hr.
rewrite hx hu expr1n mulr1 expr2 mulrA in h.
case: (eqVneq x 0)=> [->|hn].
  by rewrite inner_norm0 mulr_ge0 ?invr_ge0 ?inner_norm_nonnegative ?ltW.
have hpos : 0 < NY x by rewrite inner_norm_gt0.
rewrite ler_pM2r // in h.
by rewrite ler_pdivlMl.
Qed.
End SymbolBounds.
End SymbolOperator.
