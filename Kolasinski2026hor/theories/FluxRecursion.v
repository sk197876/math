(** MK2, 6.20, pp. 22–23. The recursively differentiated flux. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology lra.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  EuclideanHomInnerCharts InnerNorm HilbertFormCompactness RealNormUP
  NormRegularity NormDifferentialUP
  ScalarInnerProduct SymmetricForms CurrentMapDifferential
  RegularityStatement RegularityJetPartials RegularityJetRecursion
  RegularityLinearStep RegularityOmegaClasses RegularityEquationRestrict
  RegularityEquationAll HoTheoremBase EllipticSystemForms
  MeasureSubsetIntegral RealSubsetIntegralAgreement SummableRealFunctionUP
  RegularityHolderTwoLocal RegularityOmegaHolder RegularityHolderCalculus
  RegularityLinearCalculus RegularityQ2Data NormRegularityOperations NormRegularityBilinear
  NormRegularityFiniteSum NormRegularityLinearMaps NormBoundedLinearTopology
  FiniteCoordinates FieldCoordinateFunctional EuclideanRankOneInner
  FrozenCoefficientRemainder ClassOneWeakHarmonic
  RegularityLinearLocalBall Federer5215Final NormMetric
  EllipticL2.
From Federer Require Import ExteriorIndices Shuffles InnerProductUP Bilinear.
From MK2 Require Import DifferentiatedLoad CoordinateLeibniz.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FluxRecursion.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation hS := (@scalar_inner_productP R).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation GS := (inner_norm_real_norm hS).
Local Notation Q := (@euclidean_hom_inner_product R m k).
Local Notation D := (@current_map_differential R m k).

Variables (U : set X) (A : X -> S_m H R^o 2) (f : X -> Y) (Om : X -> H).

Local Definition append_flux (v : seq 'I_m * (X -> H)) (i : 'I_m) :=
  (rcons v.1 i, regularity_linear_omega_step U A v.2
    (regularity_partial hY U f v.1) i).

(** Source for [mk2_6_20_flux]: 6.20, pp. 22–23.
    Start at Omega and consume the coordinate word in order. *)
Definition mk2_6_20_flux (s : seq 'I_m) : X -> H :=
  (foldl append_flux ([::], Om) s).2.

Local Lemma append_flux_word v s :
  (foldl append_flux v s).1 = v.1 ++ s.
Proof.
elim: s v=> [|i s ih] v; first by rewrite cats0.
by rewrite /= ih /append_flux /= -cats1 -catA.
Qed.

(** Source for [mk2_6_20_flux_nil]: the empty word in 6.20, p. 22. *)
Lemma mk2_6_20_flux_nil : mk2_6_20_flux [::] = Om.
Proof. by []. Qed.

Local Lemma flux_append (s : seq 'I_m) (i : 'I_m) :
  mk2_6_20_flux (rcons s i) =
    regularity_linear_omega_step U A (mk2_6_20_flux s)
      (regularity_partial hY U f s) i.
Proof.
by rewrite [mk2_6_20_flux (rcons s i)]/mk2_6_20_flux foldl_rcons
  /append_flux /= append_flux_word.
Qed.

(** Source for [mk2_6_20_flux_rcons]: the recurrence in 6.20,
    pp. 22–23, with the coefficient derivative expressed by its
    evaluations on the two fixed Hom arguments. *)
Lemma mk2_6_20_flux_rcons (s : seq 'I_m) (i : 'I_m) x (sigma : H) :
  (forall tau xi : H, norm_class GX GS U
    (fun z => (A z [tuple tau; xi] : R^o)) 1%N) ->
  U x ->
  Q (mk2_6_20_flux (rcons s i) x) sigma =
    Q (regularity_partial hH U (mk2_6_20_flux s) [:: i] x) sigma -
    regularity_partial hS U
      (fun z => (A z [tuple D U (regularity_partial hY U f s) x; sigma] : R^o))
      [:: i] x.
Proof.
by move=> hA hx; rewrite flux_append regularity_linear_omega_stepE //
  /regularity_linear_functional.
Qed.

Hypothesis hU : forall x, U x -> norm_domain_interior (inner_norm hX) U x.
Local Notation Ds := (regularity_partial hY U f).

Local Lemma loaded_equation_agree (Omega : X -> H) g1 g2 h1 h2 :
  norm_class GX GY U g1 1 ->
  (forall x, U x -> g1 x = g2 x) ->
  (forall x, U x -> h1 x = h2 x) ->
  mk2_6_21_loaded_equation U A Omega g1 h1 ->
  mk2_6_21_loaded_equation U A Omega g2 h2.
Proof.
move=> hg hG hH hEq theta hT.
have [a [ha hb]] := hEq theta hT.
exists a; split.
  rewrite /is_elliptic_energy in ha *.
  apply: (real_subset_integral_agreement _ ha)=> x hx.
  by rewrite (regularity_differential_agree_value hg hG hx).
by apply: (real_subset_integral_agreement _ hb)=> x hx; rewrite hH.
Qed.

(** Source for [mk2_6_20_flux_class]: Remark 6.20, pp. 22–23.
    Each appended coordinate lowers the regularity of the flux by one. *)
Lemma mk2_6_20_flux_class s j :
  norm_class GX GY U f (size s + j).+1 ->
  (forall tau sigma : H, norm_class GX GS U
    (fun z => (A z [tuple tau; sigma] : R^o)) (size s + j)) ->
  norm_class GX GH U Om (size s + j) ->
  norm_class GX GH U (mk2_6_20_flux s) j.
Proof.
elim/last_ind: s j=> [|s i ih] j; first by rewrite mk2_6_20_flux_nil.
rewrite size_rcons addSn -addnS flux_append=> hf hA hOm.
apply: (regularity_linear_omega_step_class i hU _ _ (ih _ hf hA hOm)).
  move=> tau sigma; exact: norm_class_lower (leq_addl _ _) (hA tau sigma).
apply: regularity_partial_seq_class.
exact: norm_class_lower (leqnSn _) hf.
Qed.

(** Source for [mk2_6_21_loaded_equations]: Lemma 6.21(a), pp. 22–23.
    The length of the coordinate word is the differentiability order
    of the coefficient, the initial flux and the volume load. *)
Theorem mk2_6_21_loaded_equations (h : X -> Y) (s : seq 'I_m) :
  norm_class GX GY U f (size s).+1 ->
  (forall tau sigma : H, norm_class GX GS U
    (fun z => (A z [tuple tau; sigma] : R^o)) (size s)) ->
  norm_class GX GH U Om (size s) ->
  norm_class GX GY U h (size s) ->
  mk2_6_21_loaded_equation U A Om f h ->
  mk2_6_21_loaded_equation U A (mk2_6_20_flux s) (Ds s)
    (regularity_partial hY U h s).
Proof.
move=> hf hA hOm hh hEq.
(* Eliminate the coordinate word while retaining the exact finite orders. *)
move: hf hA hOm hh; elim/last_ind: s=> [|s i ih] hf hA hOm hh.
  rewrite mk2_6_20_flux_nil.
  apply: (loaded_equation_agree hf _ _ hEq)=> x hx;
    by rewrite ho_partial_nil.
rewrite size_rcons in hf hA hOm hh.
have hEq' := ih (norm_class_lower (leqnSn _) hf)
  (fun tau sigma => norm_class_lower (leqnSn _) (hA tau sigma))
  (norm_class_lower (leqnSn _) hOm) (norm_class_lower (leqnSn _) hh).
have hDs2 : norm_class GX GY U (Ds s) 2.
  by apply: regularity_partial_seq_class; rewrite !addnS addn0.
have hLs1 : norm_class GX GY U (regularity_partial hY U h s) 1.
  by apply: regularity_partial_seq_class; rewrite addnS addn0.
have hA1 tau sigma : norm_class GX GS U
    (fun z => (A z [tuple tau; sigma] : R^o)) 1.
  exact: norm_class_lower (ltn0Sn _) (hA tau sigma).
have hFlux1 : norm_class GX GH U (mk2_6_20_flux s) 1.
  by apply: mk2_6_20_flux_class; rewrite addnS addn0.
have hStep := mk2_6_21_loaded_equation_step i hU hDs2 hA1 hFlux1 hLs1 hEq'.
have hPerm : perm_eq (i :: s) (rcons s i) by rewrite perm_sym perm_rcons.
have hf' : norm_class GX GY U f (size s).+1.
  exact: norm_class_lower (leqnSn _) hf.
rewrite flux_append.
apply: (loaded_equation_agree (regularity_class_partial i hDs2) _ _ hStep).
  move=> x hx; rewrite -(regularity_partial_cons i hf' hx).
  exact: (@regularity_partial_perm R m Y _ hY U f (size s).+1
    (i :: s) (rcons s i) x (leqnn _) hf' hx hPerm).
move=> x hx; rewrite -(regularity_partial_cons i hh hx).
exact: (@regularity_partial_perm R m Y _ hY U h (size s).+1
  (i :: s) (rcons s i) x (leqnn _) hh hx hPerm).
Qed.

Section FluxCoordinates.
Local Notation I := ('I_m * 'I_k)%type.
Local Notation E := (fun r : I => euclidean_rank_one_hom
  (@coordinate_basis R m r.1) (@coordinate_basis R k r.2)).
Local Notation pc t := (@field_coordinate_functional R k t).
Local Notation P := (regularity_partial hS U).
Local Notation GA := (@scalar_absolute_value_norm R).

(** The coefficient of the differentiated residual in the proof of
    6.21, indexed by a Euclidean rank-one basis vector. *)
Definition mk2_6_21_flux_residual s (r : I) (x : X) : R^o :=
  \sum_(j : I) pc j.2 (regularity_partial hY U (Ds s) [:: j.1] x) *:
    (A x [tuple E j; E r] : R^o) -
  regularity_inner_functional hH (E r) (mk2_6_20_flux s x).

Local Lemma flux_residual_value s r x :
  norm_class GX GY U (Ds s) 1 -> U x ->
  mk2_6_21_flux_residual s r x = A x [tuple D U (Ds s) x; E r] - Q (mk2_6_20_flux s x) (E r).
Proof.
move=> hg hx.
have e : D U (Ds s) x = \sum_(j : I) pc j.2
    (regularity_partial hY U (Ds s) [:: j.1] x) *: E j.
  rewrite [LHS]regularity_hom_expansion; apply: eq_bigr=> j _.
  by rewrite elliptic_rank_one_pairing (regularity_partial_first_euclidean j.1 (leqnn 1) hg hx).
by rewrite /mk2_6_21_flux_residual e regularity_form_expand_left.
Qed.

Local Lemma flux_residual_class s r j :
  norm_class GX GY U f (size s + j).+1 ->
  (forall tau sigma : H, norm_class GX GS U
    (fun z => (A z [tuple tau; sigma] : R^o)) (size s + j)) ->
  norm_class GX GH U Om (size s + j) ->
  norm_class GX GS U (mk2_6_21_flux_residual s r) j.
Proof.
move=> hf hA hOm.
have hDf : norm_class GX GY U (Ds s) j.+1.
  by apply: regularity_partial_seq_class; rewrite addnS.
have hFlux := @mk2_6_20_flux_class s j hf hA hOm.
apply: norm_class_subtract.
  apply: norm_class_finite_sum=> // a.
  apply: norm_class_scalar_product.
    apply/regularity_scalar_class.
    have hb : norm_bounded_linear (inner_norm hY) (inner_norm hS) (pc a.2).
      by apply/regularity_scalar_bounded; exact: elliptic_coordinate_bounded.
    exact: norm_class_postcompose_linear hb (regularity_class_partial a.1 hDf).
  exact: norm_class_lower (leq_addl _ _) (hA _ _).
exact: norm_class_postcompose_linear (regularity_inner_functional_bounded hH (E r)) hFlux.
Qed.

(** The coordinate residual differentiates with the flux recurrence in
    6.20. Iterating this identity precedes the shuffle expansion in
    Lemma 6.21(b). *)
Lemma mk2_6_21_flux_residual_derivatives s r x :
  norm_class GX GY U f (size s).+1 ->
  (forall tau sigma : H, norm_class GX GS U
    (fun z => (A z [tuple tau; sigma] : R^o)) (size s)) ->
  norm_class GX GH U Om (size s) -> U x ->
  P (mk2_6_21_flux_residual [::] r) s x = mk2_6_21_flux_residual s r x.
Proof.
elim/last_ind: s x=> [|s i ih] x hf hA hOm hx.
  by apply: regularity_partial_value; split.
rewrite size_rcons in hf hA hOm.
have hf' : norm_class GX GY U f (size s).+1 := norm_class_lower (leqnSn _) hf.
have hBelow tau sigma := norm_class_lower (leqnSn _) (hA tau sigma).
have hOb := norm_class_lower (leqnSn _) hOm.
have hI z hz := ih z hf' hBelow hOb hz.
have h0 : norm_class GX GS U (mk2_6_21_flux_residual [::] r) (size s).+1.
  by apply: (@flux_residual_class [::] r (size s).+1); rewrite /= ?add0n.
have hClass : norm_class GX GS U (mk2_6_21_flux_residual s r) 1.
  by apply: (@flux_residual_class s r 1); rewrite addn1.
have hPerm : perm_eq (rcons s i) (i::s) by rewrite perm_rcons.
rewrite (@regularity_partial_perm R m R^o _ hS U (mk2_6_21_flux_residual [::] r)
  (size s).+1 (rcons s i) (i::s) x _ h0 hx hPerm); last by rewrite size_rcons.
rewrite (regularity_partial_cons i h0 hx) -(regularity_partial_agree i (fun z hz => esym (hI z hz)) hClass hx).
have hD : norm_class GX GY U (Ds s) 2.
  by apply: regularity_partial_seq_class; rewrite !addnS addn0.
have hA1 tau sigma := norm_class_lower (ltn0Sn _) (hA tau sigma).
have hO1 : norm_class GX GH U (mk2_6_20_flux s) 1.
  by apply: mk2_6_20_flux_class; rewrite addn1.
rewrite /mk2_6_21_flux_residual.
rewrite (regularity_linear_partial_coefficient i hU hD hA1 hO1 r hx).
rewrite -flux_append.
have hR : norm_class GX GY U (Ds (rcons s i)) 1.
  by apply: regularity_partial_seq_class; rewrite size_rcons addn1.
rewrite -[RHS]/(mk2_6_21_flux_residual (rcons s i) r x) (flux_residual_value r hR hx).
have hEq z (hz : U z) : regularity_partial hY U (Ds s) [:: i] z = Ds (rcons s i) z.
  rewrite -(regularity_partial_cons i hf' hz).
  have hPerm' : perm_eq (i::s) (rcons s i) by rewrite perm_sym perm_rcons.
  exact: (@regularity_partial_perm R m Y _ hY U f (size s).+1
    (i::s) (rcons s i) z (leqnn _) hf' hz hPerm').
by rewrite (regularity_differential_agree_value (regularity_class_partial i hD) hEq hx).
Qed.
Local Notation word t b := (@mk2_6_21_selected_word m t b).
Local Notation comp t r z := (pc r.2 (regularity_partial hY U (Ds t) [:: r.1] z)).
Local Notation coeff r l := (fun z => (A z [tuple E r; E l] : R^o)).

Local Fixpoint selection_all n : selection_index n :=
  match n as j return selection_index j with
  | 0 => tt
  | j.+1 => (true, selection_all j)
  end.

Local Lemma selected_all s : word s (selection_all (size s)) = s.
Proof. by elim: s=> [|i s ih] //=; rewrite ih. Qed.

Local Lemma selection_complement_empty s (b : selection_index (size s)) :
  (word s (selection_flip (size s) b) == [::]) = (b == selection_all (size s)).
Proof.
elim: s b=> [|i s ih] b; first by case: b.
by case: b=> [[] t] /=; rewrite ?ih ?eqxx.
Qed.

Local Lemma coordinate_partial_subtract (u v : X -> R^o) s x :
  norm_class GX GS U u (size s) -> norm_class GX GS U v (size s) -> U x ->
  P (fun z => u z - v z) s x = P u s x - P v s x.
Proof.
move=> hu hv hx.
pose c (b : bool) := if b then 1 : R else -1.
pose w (b : bool) := if b then u else v.
have hW b : norm_class GX GS U (w b) (size s) by case: b.
have e : (fun z => \sum_(b:bool) c b *: w b z) = (fun z => u z - v z).
  by apply: funext=> z; rewrite big_bool /= scale1r scaleN1r.
have h := @mk2_coordinate_partial_linear_sum R m U hU _ c w s x hW hx.
by rewrite e big_bool /= scale1r scaleN1r in h.
Qed.

Local Lemma selected_word_bound s (b : selection_index (size s)) :
  (size (word s b) <= size s)%N.
Proof. by rewrite mk2_6_21_selected_word_size; exact: selected_size. Qed.

Local Lemma coordinate_gradient_partial (s : seq 'I_m) (r : I) x :
  norm_class GX GY U f (size s).+1 -> U x ->
  P (fun z => comp [::] r z) s x = comp s r x.
Proof.
move=> hf hx.
have hf0 : norm_class GX GY U (Ds [::]) (size s).+1.
  apply: (norm_class_domain_agreement _ hf)=> z hz.
  by rewrite ho_partial_nil.
have hf1 : norm_class GX GY U (regularity_partial hY U (Ds [::]) [:: r.1]) (size s).
  exact: regularity_class_partial r.1 hf0.
have hpc : norm_bounded_linear (inner_norm hY) (inner_norm hS) (pc r.2).
  by apply/regularity_scalar_bounded; exact: elliptic_coordinate_bounded.
rewrite (mk2_coordinate_partial_hom hpc hf1 hx) (regularity_partial_rcons r.1 hf0 hx).
have e z : U z -> Ds [::] z = f z by move=> hz; rewrite ho_partial_nil.
have hR : norm_class GX GY U (Ds [::]) (size (rcons s r.1)).
  by rewrite size_rcons.
rewrite (mk2_coordinate_partial_agreement e hR hx) -(regularity_partial_cons r.1 hf hx).
congr (pc r.2 _).
apply: (@regularity_partial_perm R m Y _ hY U f (size s).+1
  (rcons s r.1) (r.1::s) x _ hf hx); by rewrite ?size_rcons ?leqnn ?perm_rcons.
Qed.

(** The explicit shuffle formula of 6.21(b), evaluated on a rank-one
    coordinate basis vector. The inner sum expands the gradient in that
    basis. The empty coefficient block is the undifferentiated term. *)
Theorem mk2_6_21_flux_shuffle_coordinates s (r : I) x :
  norm_class GX GY U f (size s).+1 ->
  (forall tau sigma : H, norm_class GX GS U
    (fun z => (A z [tuple tau; sigma] : R^o)) (size s)) ->
  norm_class GX GH U Om (size s) -> U x ->
  Q (mk2_6_20_flux s x) (E r) =
  Q (regularity_partial hH U Om s x) (E r) -
  \sum_(b : selection_index (size s) | word s (selection_flip (size s) b) != [::])
    \sum_(j : I) comp (word s b) j x *
      P (coeff j r) (word s (selection_flip (size s) b)) x.
Proof.
move=> hf hA hO hx.
pose c0 (j : I) z := comp [::] j z.
pose O z := regularity_inner_functional hH (E r) (Om z).
pose F j z := c0 j z * coeff j r z.
have hC j : norm_class GX GS U (c0 j) (size s).
  have hf0 : norm_class GX GY U (Ds [::]) (size s).+1.
    apply: (norm_class_domain_agreement _ hf)=> z hz; by rewrite ho_partial_nil.
  have hpc : norm_bounded_linear (inner_norm hY) (inner_norm hS) (pc j.2).
    by apply/regularity_scalar_bounded; exact: elliptic_coordinate_bounded.
  exact: norm_class_postcompose_linear hpc (regularity_class_partial j.1 hf0).
have hF j : norm_class GX GS U (F j) (size s).
  apply: norm_class_scalar_product (hA _ _).
  by apply/regularity_scalar_class.
have hO' : norm_class GX GS U O (size s).
  exact: norm_class_postcompose_linear (regularity_inner_functional_bounded hH (E r)) hO.
have hSum := norm_class_finite_sum hU hF.
have hResidual := @mk2_6_21_flux_residual_derivatives s r x hf hA hO hx.
rewrite {1}/mk2_6_21_flux_residual mk2_6_20_flux_nil in hResidual.
change (P (fun z => \sum_j F j z - O z) s x = mk2_6_21_flux_residual s r x) in hResidual.
rewrite (coordinate_partial_subtract hSum hO' hx) in hResidual.
have hTerms : P (fun z => \sum_j F j z) s x = \sum_j P (F j) s x.
  have h := @mk2_coordinate_partial_linear_sum R m U hU I (fun _ => 1) F s x hF hx.
  have he : (fun z => \sum_j (1:R) *: F j z) = (fun z => \sum_j F j z).
    by apply: funext=> z; apply: eq_bigr=> j _; rewrite scale1r.
  by rewrite he in h; rewrite h; apply: eq_bigr=> j _; rewrite scale1r.
rewrite hTerms (mk2_coordinate_partial_hom (regularity_inner_functional_bounded hH (E r)) hO hx)
  in hResidual.
pose term (b : selection_index (size s)) (j : I) :=
  comp (word s b) j x * P (coeff j r) (word s (selection_flip (size s) b)) x.
have hTerm j : P (F j) s x = \sum_b term b j.
  rewrite (mk2_6_21_coordinate_leibniz hU (hC j) (hA _ _) hx).
  apply: eq_bigr=> b _.
  have hb : (size (word s b) < (size s).+1)%N by rewrite ltnS selected_word_bound.
  by rewrite /term /c0 (coordinate_gradient_partial j (norm_class_lower hb hf) hx).
rewrite (eq_bigr _ (fun j _ => hTerm j)) exchange_big in hResidual.
pose b0 := selection_all (size s).
rewrite (bigD1 b0) //= in hResidual.
have hEmpty : word s (selection_flip (size s) b0) = [::].
  apply/eqP; by rewrite selection_complement_empty eqxx.
have hBase : \sum_j term b0 j = \sum_j comp s j x *: coeff j r x.
  apply: eq_bigr=> j _; rewrite /term /b0 selected_all.
  rewrite hEmpty.
  have -> : P (coeff j r) [::] x = coeff j r x.
    by apply: regularity_partial_value; split.
  by [].
rewrite hBase /= /mk2_6_21_flux_residual in hResidual.
have hRest : (\sum_(b | b != b0) \sum_j term b j) =
    \sum_(b | word s (selection_flip (size s) b) != [::]) \sum_j term b j.
  by apply: eq_bigl=> b; rewrite selection_complement_empty.
rewrite hRest in hResidual.
pose main : R := \sum_j comp s j x *: coeff j r x.
pose rest : R := \sum_(b | word s (selection_flip (size s) b) != [::]) \sum_j term b j.
pose Omx : R := Q (regularity_partial hH U Om s x) (E r).
pose flux : R := Q (mk2_6_20_flux s x) (E r).
change (main + rest - Omx = main - flux) in hResidual.
change (flux = Omx - rest).
lra.
Qed.
Local Notation paired tau sigma := (fun z => (A z [tuple tau; sigma] : R^o)).

Local Lemma partial_form_expand_left s x (tau sigma : H) :
  (forall v w : H, norm_class GX GS U (paired v w) (size s)) -> U x ->
  P (paired tau sigma) s x = \sum_(j : I) Q tau (E j) *: P (paired (E j) sigma) s x.
Proof.
move=> hA hx.
have e : paired tau sigma = (fun z => \sum_(j : I) Q tau (E j) *: paired (E j) sigma z).
  apply: funext=> z.
  by rewrite [in LHS](regularity_hom_expansion tau) regularity_form_expand_left.
rewrite e.
exact: (@mk2_coordinate_partial_linear_sum R m U hU I _ _ s x (fun j => hA _ _) hx).
Qed.

Local Lemma partial_form_expand_right s x (tau sigma : H) :
  (forall v w : H, norm_class GX GS U (paired v w) (size s)) -> U x ->
  P (paired tau sigma) s x = \sum_(j : I) Q sigma (E j) *: P (paired tau (E j)) s x.
Proof.
move=> hA hx.
have hSym v w : paired v w = paired w v.
  apply: funext=> z; exact: (elliptic_form_symmetric_bilinear (A z)).2.
rewrite (hSym tau sigma) (@partial_form_expand_left s x sigma tau hA hx).
by apply: eq_bigr=> j _; rewrite (hSym (E j) tau).
Qed.

(** The explicit formula in Lemma 6.21(b), pp. 22–23. Selection of
    the two increasing position blocks indexes the same shuffles
    as the manuscript. *)
Theorem mk2_6_21_flux_shuffle_selection s (sigma : H) x :
  norm_class GX GY U f (size s).+1 ->
  (forall tau xi : H, norm_class GX GS U (paired tau xi) (size s)) ->
  norm_class GX GH U Om (size s) -> U x ->
  Q (mk2_6_20_flux s x) sigma =
  Q (regularity_partial hH U Om s x) sigma -
  \sum_(b : selection_index (size s) | word s (selection_flip (size s) b) != [::])
    P (paired (D U (Ds (word s b)) x) sigma) (word s (selection_flip (size s) b)) x.
Proof.
move=> hf hA hO hx.
pose left b := word s b.
pose right b := word s (selection_flip (size s) b).
pose g b := D U (Ds (left b)) x.
pose F b (tau : H) := P (paired (g b) tau) (right b) x.
have hClasses b v w : norm_class GX GS U (paired v w) (size (right b)).
  exact: (norm_class_lower (@selected_word_bound s (selection_flip (size s) b)) (hA v w)).
have hExpand b : F b sigma = \sum_(r : I) Q sigma (E r) * F b (E r).
  exact: (@partial_form_expand_right (right b) x (g b) sigma (hClasses b) hx).
have hBasis b r : F b (E r) = \sum_(j : I) comp (left b) j x * P (coeff j r) (right b) x.
  rewrite /F (@partial_form_expand_left (right b) x (g b) (E r) (hClasses b) hx).
  apply: eq_bigr=> j _.
  have hD : norm_class GX GY U (Ds (left b)) 1.
    apply: regularity_partial_seq_class; rewrite addn1.
    have hb : (size (left b) < (size s).+1)%N by rewrite ltnS selected_word_bound.
    exact: norm_class_lower hb hf.
  by rewrite /g elliptic_rank_one_pairing
    (regularity_partial_first_euclidean _ (leqnn 1) hD hx).
have hQ v : Q v sigma = \sum_(r : I) Q sigma (E r) * Q v (E r).
  have hLin : linear (fun w => (Q v w : R^o)) := (inner_bilinear hH).2 v.
  rewrite (regularity_hom_linear_expand sigma hLin).
  by apply: eq_bigr=> r _; rewrite (elliptic_rank_one_pairing sigma r).
have hEval r := @mk2_6_21_flux_shuffle_coordinates s r x hf hA hO hx.
change (Q (mk2_6_20_flux s x) sigma = Q (regularity_partial hH U Om s x) sigma -
  \sum_(b | right b != [::]) F b sigma).
rewrite !hQ.
have hRewrite r : Q sigma (E r) * Q (mk2_6_20_flux s x) (E r) =
    Q sigma (E r) * Q (regularity_partial hH U Om s x) (E r) -
    Q sigma (E r) * \sum_(b | right b != [::]) F b (E r).
  rewrite hEval mulrBr; congr (_ - _ * _); apply: eq_bigr=> b _.
  by rewrite hBasis.
rewrite (eq_bigr _ (fun r _ => hRewrite r)) sumrB.
congr (_ - _).
rewrite (eq_bigr _ (fun b _ => hExpand b)) exchange_big.
by apply: eq_bigr=> r _; rewrite mulr_sumr.
Qed.

(** The two-block shuffle notation used in the statement of 6.21(b). *)
Theorem mk2_6_21_flux_shuffles s (sigma : H) x :
  norm_class GX GY U f (size s).+1 ->
  (forall tau xi : H, norm_class GX GS U (paired tau xi) (size s)) ->
  norm_class GX GH U Om (size s) -> U x ->
  let t := @Tuple (size s) 'I_m s (eqxx (size s)) in
  let rest (p : shuffle_index (size s)) := drop (val (val p).1) (permutation_sequence (val p).2) in
  Q (mk2_6_20_flux s x) sigma =
  Q (regularity_partial hH U Om s x) sigma -
  \sum_(p : shuffle_index (size s) | rest p != [::])
    P (paired (D U (Ds [seq tnth t i | i <- take (val (val p).1)
      (permutation_sequence (val p).2)]) x) sigma) [seq tnth t i | i <- rest p] x.
Proof.
move=> hf hA hO hx.
have hb : bijective (@shuffle_selection (size s)).
  exists (@selection_shuffle (size s));
    [exact: shuffle_selectionK | exact: selection_shuffleK].
rewrite (@mk2_6_21_flux_shuffle_selection s sigma x hf hA hO hx)
  (reindex (@shuffle_selection (size s)) (onW_bij _ hb)).
congr (_ - _).
apply: eq_big=> p.
  rewrite mk2_6_21_selected_word_positions shuffle_selection_right.
  by case: (drop (val (val p).1) (permutation_sequence (val p).2)).
by move=> _; rewrite !mk2_6_21_selected_word_positions shuffle_selection_left shuffle_selection_right.
Qed.
End FluxCoordinates.

(** Source for [mk2_6_27_flux_holder_class]: Lemma 6.27(f),
    pp. 25–26. After differentiability of f is known, the flux
    has the announced Hölder class at every order of the recurrence. *)
Lemma mk2_6_27_flux_holder_class s j delta :
  0 < delta -> delta <= 1 ->
  is_holder_jet_class hY U f (size s + j) delta ->
  (forall tau sigma : H, is_holder_jet_class hS U
    (fun z => (A z [tuple tau; sigma] : R^o)) (size s + j) delta) ->
  is_holder_jet_class hH U Om (size s + j) delta ->
  is_holder_jet_class hH U (mk2_6_20_flux s) j delta.
Proof.
move=> hd hd1; elim/last_ind: s j=> [|s i ih] j.
  by rewrite mk2_6_20_flux_nil.
rewrite size_rcons addSn -addnS flux_append=> hf hA hOm.
apply: (regularity_holder_linear_omega_step i hU hd hd1 _ _ (ih _ hf hA hOm)).
  move=> tau sigma.
  exact: (regularity_holder_class_lower_le hU hd hd1
    (leq_addl _ _) (hA tau sigma)).
have hSize : (size s <= size s + j.+1)%N by rewrite leq_addr.
have hClass := @regularity_holder_class_partial_seq R m Y _ hY U f s _ _
  hU hd hSize hf.
by rewrite addnC addnK in hClass.
Qed.

(** Source for [mk2_6_21_homogeneous_equations_finite]: Lemma 6.21(a),
    with h = 0 and precisely the finite orders in 6.20. *)
Lemma mk2_6_21_homogeneous_equations_finite s :
  norm_class GX GY U f (size s).+1 ->
  (forall tau sigma : H, norm_class GX GS U
    (fun z => (A z [tuple tau; sigma] : R^o)) (size s)) ->
  norm_class GX GH U Om (size s) ->
  regularity_weak_equation U A Om f ->
  regularity_weak_equation U A (mk2_6_20_flux s) (Ds s).
Proof.
move=> hf hA hOm hEq.
move: hf hA hOm; elim/last_ind: s=> [|s i ih] hf hA hOm.
  rewrite mk2_6_20_flux_nil; apply: regularity_weak_equation_agree hEq.
    by move=> x hx; rewrite ho_partial_nil.
  exact: hf.
rewrite size_rcons in hf hA hOm.
have hf' : norm_class GX GY U f (size s).+1 := norm_class_lower (leqnSn _) hf.
have hEq' := ih hf' (fun tau sigma => norm_class_lower (leqnSn _) (hA tau sigma))
  (norm_class_lower (leqnSn _) hOm).
have hDs2 : norm_class GX GY U (Ds s) 2.
  by apply: regularity_partial_seq_class; rewrite !addnS addn0.
have hA1 tau sigma : norm_class GX GS U
    (fun z => (A z [tuple tau; sigma] : R^o)) 1.
  exact: norm_class_lower (ltn0Sn _) (hA tau sigma).
have hFlux1 : norm_class GX GH U (mk2_6_20_flux s) 1.
  by apply: mk2_6_20_flux_class; rewrite addnS addn0.
have hStep := regularity_linear_equation_step i hU hDs2 hA1 hFlux1 hEq'.
have hPerm : perm_eq (i :: s) (rcons s i) by rewrite perm_sym perm_rcons.
rewrite flux_append.
apply: (regularity_weak_equation_agree _ (regularity_class_partial i hDs2) hStep)=> x hx.
rewrite -(regularity_partial_cons i hf' hx).
exact: (@regularity_partial_perm R m Y _ hY U f (size s).+1
  (i :: s) (rcons s i) x (leqnn _) hf' hx hPerm).
Qed.

(** Source for [mk2_6_21_homogeneous_equations]: Lemma 6.21(a),
    pp. 22–23, for h = 0 and the smooth data of Remark 6.25.
    Differentiate the equation once for each appended letter. *)
Theorem mk2_6_21_homogeneous_equations :
  (forall j, norm_class GX GY U f j) ->
  (forall j (tau sigma : H), norm_class GX GS U
    (fun z => (A z [tuple tau; sigma] : R^o)) j) ->
  (forall j, norm_class GX GH U Om j) ->
  regularity_weak_equation U A Om f ->
  forall s, regularity_weak_equation U A (mk2_6_20_flux s) (Ds s).
Proof.
move=> hf hA hOm hEq s.
exact: (@mk2_6_21_homogeneous_equations_finite s
  (hf _) (hA _) (hOm _) hEq).
Qed.

Local Lemma holder_class_from_coordinate_words (g : X -> Y) p j delta :
  0 < delta -> norm_class GX GY U g p.+1 ->
  (forall s : seq 'I_m, size s = p ->
    is_holder_jet_class hY U (regularity_partial hY U g s) j delta) ->
  is_holder_jet_class hY U g (p + j) delta.
Proof.
move=> hd; elim: p g=> [|p ih] g hg hWord.
  have hEmpty := hWord [::] erefl.
  apply: (regularity_holder_class_agree hU hd _ hEmpty)=> x hx.
  by rewrite ho_partial_nil.
rewrite addSn; apply/regularity_holder_jet_class_succ; split.
  exact: norm_class_lower (ltn0Sn _) hg.
move=> i.
have hD : norm_class GX GY U (regularity_partial hY U g [:: i]) p.+1.
  exact: regularity_class_partial i hg.
apply: (ih _ hD)=> s hs.
have hSize : size (rcons s i) = p.+1 by rewrite size_rcons hs.
apply: (regularity_holder_class_agree hU hd _ (hWord _ hSize))=> x hx.
apply/esym; apply: (@regularity_partial_rcons R m Y _ hY U g s i x _ hx).
rewrite hs; exact: norm_class_lower (leqnSn _) hg.
Qed.

(** Source for [mk2_6_27_linear_regularity]: Lemma 6.27(e),
    pp. 25–26. Use the local difference-quotient estimate on the
    last differentiated equation, then assemble the coordinate
    derivatives. The qualitative assertion holds on any open U
    because the local step shrinks its balls. *)
Theorem mk2_6_27_linear_regularity q delta :
  (0 < m)%N -> 0 < delta -> delta < 1 ->
  @open (real_norm_metric_space GX) U ->
  (forall x, U x -> is_strongly_elliptic_form (A x)) ->
  (forall tau sigma : H, is_holder_jet_class hS U
    (fun z => (A z [tuple tau; sigma] : R^o)) q delta) ->
  is_holder_jet_class hH U Om q delta ->
  is_holder_jet_class hY U f 1 delta ->
  regularity_weak_equation U A Om f ->
  is_holder_jet_class hY U f q.+1 delta.
Proof.
move=> hm hd hd1 hOpen hEll hA hOm hf hEq.
have hDelta := ltW hd1.
move: hA hOm; elim: q=> [|q ih] hA hOm; first exact hf.
have hBelow tau sigma := regularity_holder_class_lower_le hU hd hDelta
  (leqnSn q) (hA tau sigma).
have hPrevious := ih hBelow (regularity_holder_class_lower_le hU hd hDelta
  (leqnSn q) hOm).
rewrite -addn2; apply: (holder_class_from_coordinate_words hd hPrevious.1)=> s hSize.
have hG : is_holder_jet_class hY U (Ds s) 1 delta.
  have hSizeLe : (size s <= q.+1)%N by rewrite hSize leqnSn.
  have h := @regularity_holder_class_partial_seq R m Y _ hY U f s _ _
    hU hd hSizeLe hPrevious.
  by rewrite hSize subSnn in h.
have hO : is_holder_jet_class hH U (mk2_6_20_flux s) 1 delta.
  by apply: mk2_6_27_flux_holder_class=> //; rewrite hSize addn1.
have hEqS : regularity_weak_equation U A (mk2_6_20_flux s) (Ds s).
  apply: mk2_6_21_homogeneous_equations_finite=> //; rewrite hSize.
  - exact: hPrevious.1.
  - by move=> tau sigma; exact: (hBelow tau sigma).1.
  - exact: (regularity_holder_class_lower_le hU hd hDelta (leqnSn q) hOm).1.
have hA0 tau sigma := regularity_holder_class_lower_le hU hd hDelta
  (leq0n _) (hA tau sigma).
have hA1 tau sigma := regularity_holder_class_lower_le hU hd hDelta
  (ltn0Sn _) (hA tau sigma).
exact (@regularity_linear_local_jet R m k U A (mk2_6_20_flux s) (Ds s) delta
  (@federer_5_2_14_holds_proved R m k hm) hd hd1 hOpen hEll hA0 hA1 hO hG hEqS).
Qed.

(** Source for [mk2_6_27_linear_qualitative]: Lemma 6.27(e–f),
    pp. 25–26. With q the order of the coefficient and initial flux,
    f has order q+1 and the flux at a word s has order q - size s. *)
Corollary mk2_6_27_linear_qualitative q delta :
  (0 < m)%N -> 0 < delta -> delta < 1 ->
  @open (real_norm_metric_space GX) U ->
  (forall x, U x -> is_strongly_elliptic_form (A x)) ->
  (forall tau sigma : H, is_holder_jet_class hS U
    (fun z => (A z [tuple tau; sigma] : R^o)) q delta) ->
  is_holder_jet_class hH U Om q delta ->
  is_holder_jet_class hY U f 1 delta ->
  regularity_weak_equation U A Om f ->
  is_holder_jet_class hY U f q.+1 delta /\
  forall s : seq 'I_m, (size s <= q)%N ->
    is_holder_jet_class hH U (mk2_6_20_flux s) (q - size s) delta /\
    regularity_weak_equation U A (mk2_6_20_flux s) (Ds s).
Proof.
move=> hm hd hd1 hOpen hEll hA hOm hf hEq.
have hRegular := mk2_6_27_linear_regularity hm hd hd1 hOpen hEll hA hOm hf hEq.
split=> // s hs.
have hOrder : (size s + (q - size s) = q)%N by rewrite addnC subnK.
split.
  have hOrderF := regularity_holder_class_lower_le hU hd (ltW hd1) (leqnSn q) hRegular.
  by apply: (mk2_6_27_flux_holder_class hd (ltW hd1)); rewrite hOrder.
apply: mk2_6_21_homogeneous_equations_finite=> //.
- exact: norm_class_lower (leq_ltn_trans hs (ltnSn q)) hRegular.1.
- move=> tau sigma; exact: norm_class_lower hs (hA tau sigma).1.
- exact: norm_class_lower hs hOm.1.
Qed.

End FluxRecursion.
