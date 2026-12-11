(** Federer (1969), 5.2.15(8)–(10), p. 554, and 3.1.11, pp. 220–223:
    the classes of the maps used in the induction of the proof on
    p. 558. For f of class q on U and G of class q + 1 on V:
    - D_s f is of class q - size s (3.1.11, p. 223);
    - psi(x) = [x, f(x), Df(x)] is of class q - 1, hence the maps
      y |-> <tau o sigma, A(y)> = <(0, 0, tau) o (0, 0, sigma),
      D^2 G(psi(y))> are of class q - 1 (chain rule 3.1.11, p. 221);
    - Omega_i is of class q - 1, and the recursion (10) lowers the class
      by one, so Omega_s is of class q - size s for
      1 <= size s <= q - 1.
    The class of the recursion step is proved for the general linear
    recursion of [regularity_linear_omega_step]. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals.
From Federer Require Import Hom Bilinear TensorUP GrassmannAbbreviations
  FiniteCoordinates FieldCoordinateFunctional EuclideanInnerProduct
  EuclideanHomInnerCharts EuclideanRankOneInner InnerProductUP InnerNorm
  HilbertFormCompactness ProductInner ProductInnerPairRegularity
  ScalarInnerProduct RealNormUP NormBoundedLinearTopology NormDifferentialUP
  NormRegularity NormRegularityOperations NormRegularityLinearMaps
  NormRegularityBilinear NormRegularityFiniteSum NormClassHigherUP
  NormClassHigherDerivative NormHigherDifferentialUP ContinuousMultilinearUP
  ContinuousMultilinearNorm ContinuousMultilinearEvaluationBound
  ContinuousMultilinearSealed SymmetricForms EllipticSystemForms
  EllipticSymbolOperator EllipticHessian FrozenCoefficientRemainder
  ClassOneWeakHarmonic CurrentMapDifferential RegularityStatement
  RegularityJetPartials RegularityJetRecursion RegularityQ2Data
  RegularityOmega RegularityLiftCalculus RegularityLinearCalculus
  RegularityLinearStep.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section RegularityPartialSeqClass.
Variables (R : realType) (m : nat) (W : lmodType R) (C : W -> W -> R).
Hypothesis hC : is_inner_product C.
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GW := (inner_norm_real_norm hC).
Local Notation Dp := (regularity_partial hC).

(** Source for [regularity_partial_seq_class]: Federer 3.1.11,
    pp. 220–223: for g of class size s + j on U the ordered partial
    D_s g is of class j on U. *)
Lemma regularity_partial_seq_class (U : set X) (g : X -> W) (s : seq 'I_m)
    j :
  norm_class GX GW U g (size s + j) -> norm_class GX GW U (Dp U g s) j.
Proof.
elim: s j=> [|i s ih] j hg.
  apply: (norm_class_domain_agreement _ hg)=> x hx; apply/esym.
  apply: (@regularity_partial_value R m W C hC U g [::] x (g x)).
  by split.
have hs : norm_class GX GW U (Dp U g s) j.+1.
  by apply: ih; rewrite addnS.
have hg1 : norm_class GX GW U g (size s).+1.
  by apply: norm_class_lower hg; rewrite /= addSn ltnS leq_addr.
apply: (norm_class_domain_agreement _ (regularity_class_partial i hs)).
by move=> x hx; rewrite (regularity_partial_cons i hg1 hx).
Qed.
End RegularityPartialSeqClass.

Section RegularityOmegaClasses.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation hS := (scalar_inner_productP R).
Local Notation Q := (@euclidean_hom_inner_product R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation GSi := (inner_norm_real_norm hS).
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
Local Notation hN2 := (continuous_multilinear_norm_is_norm GS (hZG 2%N)).
Local Notation D := (@current_map_differential R m k).
Local Notation e := (@coordinate_basis R m).
Local Notation ey := (@coordinate_basis R k).
Local Notation I := ('I_m * 'I_k)%type.
Local Notation E := (fun q : I => euclidean_rank_one_hom (e q.1) (ey q.2)).
Local Notation Pc j := (@field_coordinate_functional R k j).
Local Notation J := (@regularity_integrand_jet R m k).

Let toS (U : set X) (f : X -> R^o) j :
  norm_class GX GSi U f j -> norm_class GX GS U f j.
Proof. by move=> h; apply/regularity_scalar_class. Qed.

Let toSi (U : set X) (f : X -> R^o) j :
  norm_class GX GS U f j -> norm_class GX GSi U f j.
Proof. by move=> h; apply/regularity_scalar_class. Qed.

(** Source for [regularity_second_class]: Federer 3.1.11, p. 221: for G
    of class p + 2 on V the map z |-> <w1 o w2, D^2 G(z)> is of class p
    on V. *)
Lemma regularity_second_class (V : set P) (G : P -> R^o) (w1 w2 : P)
    (p : nat) :
  norm_class GP GS V G p.+2 ->
  norm_class GP GS V (fun z => (regularity_second V G w1 w2 z : R^o)) p.
Proof.
move=> hG.
have hG2 : norm_class GP GS V G 2.
  by apply: norm_class_lower hG; rewrite ltnS ltnS leq0n.
have hcl : norm_class GP hN2 V (J V G 2) p.
  exact: (@norm_class_higher_derivative_field R 2 p P R^o NP NS GP GS
    ZG evG ZNG hZG
    (fun j => @ContinuousMultilinear.space R j P (ZG 2%N) NP (ZNG 2%N) GP hN2)
    (fun j =>
      @ContinuousMultilinear.evaluation R j P (ZG 2%N) NP (ZNG 2%N) GP hN2)
    (fun j => @ContinuousMultilinear.norm R j P (ZG 2%N) NP (ZNG 2%N) GP hN2)
    (fun j => @ContinuousMultilinear.laws R j P (ZG 2%N) NP (ZNG 2%N) GP hN2)
    V G (J V G 2) hG (regularity_jet_fields hG2 (leqnn 2)).1).
pose u2 := [ffun j : 'I_2 => tnth [tuple w1; w2] j].
exact: (@norm_class_postcompose_linear R P (ZG 2%N) R^o NP (ZNG 2%N) NS GP
  hN2 GS V _ (evG 2%N u2) p
  (continuous_multilinear_evaluation_bounded GP (hZG 2%N) u2) hcl).
Qed.

(** Source for [regularity_lift_class_order]: Federer 5.2.15(3),
    p. 554, and 3.1.11, p. 221: psi is of class j on U for f of class
    j + 1 on U. *)
Lemma regularity_lift_class_order (U : set X) (f : X -> Y) (j : nat) :
  (forall y, U y -> norm_domain_interior NX U y) ->
  norm_class GX GY U f j.+1 -> norm_class GX GP U (regularity_lift U f) j.
Proof.
move=> hU hf.
have hb : norm_bounded_linear NX NX (regularity_identity_hom R m).
  by exists 1; split=> // h; rewrite mul1r.
have hid : norm_class GX GX U (fun x => x) j.
  exact: (norm_class_linear GX GX j hU hb).
have hf1 : norm_class GX GY U f j := norm_class_lower (leqnSn j) hf.
have hDf : norm_class GX GH U (D U f) j :=
  elliptic_hilbert_differential_class hf.
exact: (norm_class_inner_pair (norm_class_inner_pair hid hf1) hDf).
Qed.

(** Source for [regularity_linear_frozen_partial]: Federer 3.1.11,
    pp. 220–223: with Dg(x) = sum_r <e_r1, Dg(x)>_r2 E_r frozen at x,
      D_i [y |-> <Dg(x) o sigma, A(y)>](x)
        = sum_r <e_r1, Dg(x)>_r2 D_i [y |-> <E_r o sigma, A(y)>](x). *)
Lemma regularity_linear_frozen_partial (U : set X) (A : X -> S_m H R^o 2)
    (g : X -> Y) (i : 'I_m) x (sigma : H) :
  (forall y, U y -> norm_domain_interior NX U y) ->
  (forall tau sigma', norm_class GX GSi U
    (fun y => (A y [tuple tau; sigma'] : R^o)) 1) ->
  norm_class GX GY U g 1 -> U x ->
  regularity_partial hS U (fun y => (A y [tuple D U g x; sigma] : R^o))
    [:: i] x =
  \sum_(r : I) Pc r.2 (regularity_partial hY U g [:: r.1] x) *:
    regularity_partial hS U (fun y => (A y [tuple E r; sigma] : R^o))
      [:: i] x.
Proof.
move=> hU hA hg hx.
have hDg : D U g x =
    \sum_(r : I) Pc r.2 (regularity_partial hY U g [:: r.1] x) *: E r.
  rewrite [LHS]regularity_hom_expansion; apply: eq_bigr=> r _.
  rewrite elliptic_rank_one_pairing.
  by rewrite (regularity_partial_first_euclidean r.1 (leqnn 1) hg hx).
have hfz : (fun y => (A y [tuple D U g x; sigma] : R^o)) =
    (fun y => \sum_(r : I) Pc r.2 (regularity_partial hY U g [:: r.1] x) *:
      (A y [tuple E r; sigma] : R^o)).
  by apply: funext=> y; rewrite hDg regularity_form_expand_left.
have hsc (r : I) : norm_class GX GSi U (fun y =>
    Pc r.2 (regularity_partial hY U g [:: r.1] x) *:
      (A y [tuple E r; sigma] : R^o)) 1.
  exact: norm_class_scale (hA _ _).
rewrite hfz (regularity_partial_sum i hU hsc hx); apply: eq_bigr=> r _.
exact: (regularity_partial_scale _ i (hA _ _) hx).
Qed.

(** Source for [regularity_linear_omega_step_class]: Federer 5.2.15(10),
    p. 554, with 3.1.11, pp. 220–223: if g, Omega and the maps
    y |-> <tau o sigma, A(y)> are of class j + 1 on U, then Omega' is of
    class j on U. *)
Lemma regularity_linear_omega_step_class (U : set X)
    (A : X -> S_m H R^o 2) (Om : X -> H) (g : X -> Y) (i : 'I_m) (j : nat) :
  (forall y, U y -> norm_domain_interior NX U y) ->
  (forall tau sigma, norm_class GX GSi U
    (fun y => (A y [tuple tau; sigma] : R^o)) j.+1) ->
  norm_class GX GY U g j.+1 -> norm_class GX GH U Om j.+1 ->
  norm_class GX GH U (regularity_linear_omega_step U A Om g i) j.
Proof.
move=> hU hA hg hOm.
have hA1 tau sigma : norm_class GX GSi U
    (fun y => (A y [tuple tau; sigma] : R^o)) 1.
  exact: norm_class_lower (ltn0Sn j) (hA tau sigma).
have hg1 : norm_class GX GY U g 1 := norm_class_lower (ltn0Sn j) hg.
have hPcS l : norm_bounded_linear NY (inner_norm hS) (Pc l).
  by apply/regularity_scalar_bounded; exact: elliptic_coordinate_bounded.
pose cf (r : I) x : R^o :=
  regularity_inner_functional hH (E r) (regularity_partial hH U Om [:: i] x) -
  \sum_(r' : I) Pc r'.2 (regularity_partial hY U g [:: r'.1] x) *:
    regularity_partial hS U (fun y => (A y [tuple E r'; E r] : R^o))
      [:: i] x.
have hcf r : norm_class GX GS U (cf r) j.
  apply: toS; apply: norm_class_subtract.
    exact: norm_class_postcompose_linear
      (regularity_inner_functional_bounded hH (E r))
      (regularity_class_partial i hOm).
  apply: norm_class_finite_sum=> // r'.
  apply: norm_class_scalar_product.
    apply: toS; exact: norm_class_postcompose_linear (hPcS r'.2)
      (regularity_class_partial r'.1 hg).
  exact: regularity_class_partial i (hA _ _).
have hsum := norm_class_finite_sum hU
  (fun r : I => norm_class_scalar_product (hcf r)
    (norm_class_constant GX GH (E r) j hU)).
apply: (norm_class_domain_agreement _ hsum)=> x hx.
rewrite [RHS]regularity_hom_expansion; apply: eq_bigr=> r _.
rewrite (regularity_linear_omega_stepE Om g i (E r) hA1 hx).
rewrite /regularity_linear_functional.
by rewrite (regularity_linear_frozen_partial i (E r) hU hA1 hg1 hx).
Qed.
End RegularityOmegaClasses.
