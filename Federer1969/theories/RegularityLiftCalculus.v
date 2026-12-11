(** Federer (1969), 5.2.15, pp. 554–555: the calculus of the
    compositions x |-> <w, DG(psi(x))> used in the integration by
    parts. For G of class 2 on V the map z |-> <w, DG(z)> has the
    differential u |-> <w o u, D^2 G(z)>, by 3.1.11, pp. 218–219; for
    f of class 2 on U the map psi(x) = [x, f(x), Df(x)] is of class 1
    on U and Dpsi(x)(e_i) = [e_i, D_i f(x), D D_i f(x)], by 3.1.11,
    pp. 220–223, and the symmetry of D^2 f. The chain rule of 3.1.1,
    p. 210, gives the partial derivative D_i <w, DG(psi(x))>. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanHomInnerCharts InnerProductUP InnerNorm
  HilbertFormCompactness ProductInner ProductInnerDifferential
  ProductInnerPairRegularity RealNormUP NormDifferentialUP
  NormDifferentialLinear NormDifferentialLocal NormDifferentialDirectional
  NormDifferentialFiniteCalculus NormClassOneUP NormClassHigherUP
  NormClassHigherFields NormClassHigherDerivative NormHigherDifferentialUP
  NormHigherDifferentialFields NormRegularity NormRegularityOperations
  NormRegularityLinearMaps ContinuousMultilinearUP ContinuousMultilinearNorm
  ContinuousMultilinearEvaluationBound ContinuousMultilinearSealed
  CurrentMapDifferential EllipticDirectionalDerivative EllipticHessian
  RegularityStatement RegularityJetPartials RegularityJetRecursion
  SegmentAverageCalculus RegularityQ2Data.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section RegularityLiftCalculus.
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
Local Notation hN1 := (continuous_multilinear_norm_is_norm GS (hZG 1%N)).
Local Notation WG := (fun j =>
  @ContinuousMultilinear.space R j P (ZG 1%N) NP (ZNG 1%N) GP hN1).
Local Notation ewG := (fun j =>
  @ContinuousMultilinear.evaluation R j P (ZG 1%N) NP (ZNG 1%N) GP hN1).
Local Notation WNG := (fun j =>
  @ContinuousMultilinear.norm R j P (ZG 1%N) NP (ZNG 1%N) GP hN1).
Local Notation hWG := (fun j =>
  @ContinuousMultilinear.laws R j P (ZG 1%N) NP (ZNG 1%N) GP hN1).
Local Notation D := (@current_map_differential R m k).
Local Notation e := (@coordinate_basis R m).

Variables (V : set P) (G : P -> R^o).

(** Source for [regularity_first_differential]: Federer 3.1.11,
    pp. 218–219: the differential of z |-> <w, DG(z)> at z is
    u |-> <w o u, D^2 G(z)>. *)
Lemma regularity_first_differential (w z : P) :
  norm_class GP GS V G 2 -> V z ->
  exists L : Hom P R^o,
    has_norm_differential NP NS V
      (fun y => (regularity_first V G w y : R^o)) z L /\
    forall u, L u = regularity_second V G w u z.
Proof.
move=> hG hz.
have hJ1 := (regularity_jet_fields hG (isT : (1 <= 2)%N)).1.
have hJ2 := (regularity_jet_fields hG (leqnn 2)).1.
have [L [hL he]] := @norm_higher_differential_field_step_elim R P R^o NP GP
  ZG evG ZNG V G 1%N (regularity_integrand_jet V G 1) z
  (regularity_integrand_jet V G 2 z) hJ1 (hJ2 z hz).
pose u1 := [ffun j : 'I_1 => tnth [tuple w] j].
have hb := continuous_multilinear_evaluation_bounded GP (hZG 1%N) u1.
exists (hom_comp (evG 1%N u1) L); split.
  exact: (norm_differential_postcompose GP hL hb).
move=> u; rewrite hom_compE he segment_successor_pair.
by rewrite /regularity_second.
Qed.

(** Source for [regularity_first_class]: Federer 3.1.11, p. 221: for
    G of class p + 1 the map z |-> <w, DG(z)> is of class p. *)
Lemma regularity_first_class (w : P) (p : nat) :
  (1 <= p)%N -> norm_class GP GS V G p.+1 ->
  norm_class GP GS V (fun z => (regularity_first V G w z : R^o)) p.
Proof.
move=> hp hG.
have hG2 : norm_class GP GS V G 2 :=
  norm_class_lower (hp : (2 <= p.+1)%N) hG.
have hJ1 := (regularity_jet_fields hG2 (isT : (1 <= 2)%N)).1.
have hcl : norm_class GP hN1 V (regularity_integrand_jet V G 1) p.
  exact: (@norm_class_higher_derivative_field R 1%N p P R^o NP NS GP GS
    ZG evG ZNG hZG WG ewG WNG hWG V G (regularity_integrand_jet V G 1)
    hG hJ1).
pose u1 := [ffun j : 'I_1 => tnth [tuple w] j].
exact: (@norm_class_postcompose_linear R P (ZG 1%N) R^o NP (ZNG 1%N) NS GP
  hN1 GS V _ (evG 1%N u1) p
  (continuous_multilinear_evaluation_bounded GP (hZG 1%N) u1) hcl).
Qed.

(** Source for [regularity_identity_hom]: the identity of R^m, the
    first component of psi in Federer 5.2.15(3), p. 554. *)
Definition regularity_identity_hom : Hom X X.
Proof.
apply: (@HomMap R X X (fun x => x)).
by apply/asboolP=> c x y.
Defined.

Local Lemma identity_bounded :
  norm_bounded_linear NX NX regularity_identity_hom.
Proof. by exists 1; split=> // h; rewrite mul1r. Qed.

Variables (U : set X) (f : X -> Y).
Hypothesis hU : forall y, U y -> norm_domain_interior NX U y.
Local Notation psi := (regularity_lift U f).
Local Notation Ds := (regularity_partial hY U f).

(** Source for [regularity_lift_class]: Federer 5.2.15(3), p. 554,
    and 3.1.11, p. 221: psi is of class 1 on U for f of class 2. *)
Lemma regularity_lift_class :
  norm_class GX GY U f 2 -> norm_class GX GP U psi 1.
Proof.
move=> hf.
have hid : norm_class GX GX U (fun x => x) 1.
  exact: (norm_class_linear GX GX 1 hU identity_bounded).
have hf1 : norm_class GX GY U f 1 := norm_class_lower (isT : (1 <= 2)%N) hf.
have hDf : norm_class GX GH U (D U f) 1 :=
  elliptic_hilbert_differential_class hf.
exact: (norm_class_inner_pair (norm_class_inner_pair hid hf1) hDf).
Qed.

(** Source for [regularity_lift_differential]: Federer 3.1.11,
    pp. 220–223: Dpsi(x)(e_i) = [e_i, D_i f(x), D D_i f(x)]. *)
Lemma regularity_lift_differential x :
  norm_class GX GY U f 2 -> U x ->
  exists L : Hom X P, has_norm_differential NX NP U psi x L /\
    forall i, L (e i) = ((e i, Ds [:: i] x), D U (Ds [:: i]) x).
Proof.
move=> hf hx.
have hf1 : norm_class GX GY U f 1 := norm_class_lower (isT : (1 <= 2)%N) hf.
have [Df hDf] := (norm_class_firstP _ _ _ _).1 hf1.
have hDx := norm_class_one_differential hDf hx.
have hDU : D U f x = Df x := current_map_differential_unique hDx.
have hid := @norm_differential_linear R X X NX NX GX GX U x
  regularity_identity_hom (hU hx) identity_bounded.
have hp1 := norm_differential_inner_pair GX hid hDx.
have [Hf [hHf hHfv]] := @elliptic_hessian_directional R m k U f x hf hx.
have hp2 := norm_differential_inner_pair GX hp1 hHf.
exists (product_pair_hom (product_pair_hom regularity_identity_hom (Df x)) Hf).
split; first exact: hp2.
move=> i; rewrite !product_pair_homE hHfv.
have hDsi y : U y -> Ds [:: i] y = D U f y (e i).
  move=> hy; exact: (regularity_partial_first_euclidean i (leqnn 1) hf1 hy).
rewrite -hDU -hDsi //; congr (_, _).
have hDs1 : norm_class GX GY U (Ds [:: i]) 1 := regularity_class_partial i hf.
have [M hM] := (norm_class_firstP _ _ _ _).1 hDs1.
have hMx := norm_class_one_differential hM hx.
rewrite (current_map_differential_unique hMx).
apply: current_map_differential_unique.
apply: (norm_differential_domain_agreement GX _ hMx)=> y hy.
by rewrite elliptic_directional_derivativeE // hDsi.
Qed.

Hypothesis hV : forall x, U x -> V (psi x).

(** Source for [regularity_first_lift_field]: Federer 3.1.1, p. 210,
    the chain rule: for G of class 2 and f of class 2 the map
    x |-> <w, DG(psi(x))> is of class 1 on U with
    D_i <w, DG(psi(x))> = <w o Dpsi(x)(e_i), D^2 G(psi(x))>. *)
Lemma regularity_first_lift_field (w : P) :
  norm_class GP GS V G 2 -> norm_class GX GY U f 2 ->
  exists Lb : X -> Hom X R^o,
    is_norm_class_one_field NX NS U
      (fun x => (regularity_first V G w (psi x) : R^o)) Lb /\
    forall x i, U x -> Lb x (e i) =
      regularity_second V G w ((e i, Ds [:: i] x), D U (Ds [:: i]) x)
        (psi x).
Proof.
move=> hG hf.
have hcl : norm_class GX GS U
    (fun x => (regularity_first V G w (psi x) : R^o)) 1.
  exact: (norm_class_compose_on hV (regularity_lift_class hf)
    (regularity_first_class w (leqnn 1) hG)).
have [Lb hLb] := (norm_class_firstP _ _ _ _).1 hcl.
exists Lb; split=> // x i hx.
have [Lp [hLp hLpe]] := regularity_lift_differential hf hx.
have [Lw [hLw hLwe]] := regularity_first_differential w hG (hV hx).
have hc := norm_differential_compose_on GX GP GS hV hLp hLw.
rewrite (norm_differential_unique GX GS (norm_class_one_differential hLb hx)
  hc).
by rewrite hom_compE hLpe hLwe.
Qed.

(** Source for [regularity_second_lift_zero]: Federer 3.1.11, p. 220,
    x |-> <w1 o w2, D^2 G(psi(x))> is continuous on U. *)
Lemma regularity_second_lift_zero (w1 w2 : P) :
  norm_class GP GS V G 2 -> norm_class GX GY U f 2 ->
  norm_class_zero NX NS U
    (fun x => (regularity_second V G w1 w2 (psi x) : R^o)).
Proof.
move=> hG hf.
have h0 : norm_class GP GS V
    (fun z => (regularity_second V G w1 w2 z : R^o)) 0.
  exact: (norm_class_zeroP GP GS _ _).2 (regularity_second_class_zero w1 w2 hG).
have hp0 : norm_class GX GP U psi 0.
  exact: norm_class_lower (isT : (0 <= 1)%N) (regularity_lift_class hf).
exact: (norm_class_zeroP GX GS _ _).1 (norm_class_compose_on hV hp0 h0).
Qed.
End RegularityLiftCalculus.
