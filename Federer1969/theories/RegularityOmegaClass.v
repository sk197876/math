(** Federer (1969), 5.2.15(8)–(9), p. 554: Omega_i is of class 1 on U
    whenever f is of class 2 on U and q >= 2. By (9) and 1.7.9, p. 35,
      Omega_i(x) = sum_q c_q(x) E_q,
      c_q(x) = <[0, E_q(e_i), 0], DG(psi(x))>
               - <[0, 0, E_q] o [e_i, D_i f(x), 0], D^2 G(psi(x))>,
    with psi(x) = [x, f(x), Df(x)] of class 1 on U. Since G is of class
    q + 1 >= 3 on V, the maps DG and D^2 G are of class 1 on V by
    3.1.11, p. 221; the chain rule 3.1.11, p. 221, and the bounded
    bilinear law 3.1.11, p. 220, give the class of each c_q. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import Hom TensorUP TensorFamilyUP FamilyUpdate
  GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct
  EuclideanHomInnerCharts EuclideanRankOneInner InnerProductUP InnerNorm
  InnerMetric HilbertFormCompactness ProductInner ProductInnerPairRegularity
  RealNormUP NormMetric NormBoundedLinearTopology NormBoundedBilinearUP
  NormDifferentialUP
  NormRegularity NormRegularityOperations NormRegularityLinearMaps
  NormRegularityBilinear NormRegularityFiniteSum NormClassHigherUP
  NormClassHigherDerivative NormHigherDifferentialUP ContinuousMultilinearUP
  ContinuousMultilinearNorm ContinuousMultilinearSealed SymmetricForms
  CurrentMapDifferential RegularityStatement RegularityJetPartials
  RegularityJetRecursion RegularityQ2Data RegularityOmega
  RegularityLiftCalculus.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section RegularityOmegaClass.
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
Local Notation NT := (real_norm_metric_space GX).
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
Local Notation e := (@coordinate_basis R m).
Local Notation ey := (@coordinate_basis R k).
Local Notation I := ('I_m * 'I_k)%type.
Local Notation E := (fun q : I => euclidean_rank_one_hom (e q.1) (ey q.2)).
Local Notation J := (@regularity_integrand_jet R m k).

(** Source for [regularity_omega_class_pair]: the argument family
    (w1, v) of <w1 o v, D^2 G(z)> in Federer 5.2.15(9), p. 554, after
    replacing its last entry. *)
Local Lemma regularity_omega_class_pair (w1 w2 v : P) :
  @family_with 2 (fun _ => P) [ffun j => tnth [tuple w1; w2] j] ord_max v =
    [ffun j => tnth [tuple w1; v] j].
Proof.
apply/ffunP=> j; case: j=> [[|[|j]] hj] //.
- rewrite family_with_out; last by apply/eqP=> /(congr1 val).
  by rewrite !ffunE.
- by rewrite (_ : Ordinal hj = ord_max) ?family_with_in ?ffunE //;
    exact: val_inj.
Qed.

(** Source for [regularity_omega_class_bilinear]: Federer 3.1.11,
    p. 219: the map (Z, v) |-> Z(w1, v) on the space of continuous
    bilinear maps of P is bounded bilinear, with constant |w1|. *)
Local Lemma regularity_omega_class_bilinear (w1 : P) :
  norm_bounded_bilinear (ZNG 2%N) NP NS
    (fun (Z : ZG 2%N) (v : P) =>
      (evG 2%N [ffun j => tnth [tuple w1; v] j] Z : R^o)).
Proof.
split; first split.
- move=> v; exact: hom_linear.
- move=> Z.
  have hm := continuous_multilinear_evaluation (hZG 2%N) Z.
  move=> a u v.
  have := hm [ffun j => tnth [tuple w1; (0 : P)] j] ord_max a u v.
  by rewrite /= !regularity_omega_class_pair.
exists (NP w1); split; first exact: (real_seminorm_nonnegative GP.1 w1).
move=> Z v.
have := multilinear_operator_bound
  (continuous_multilinear_norm_laws (hZG 2%N) Z)
  [ffun j => tnth [tuple w1; v] j].
by rewrite big_ord_recr big_ord1 /= !ffunE /= mulrCA.
Qed.

(** Source for [regularity_omega_first_class]: Federer 5.2.15(8)–(9),
    p. 554: for q >= 2 and f of class 2 on U, Omega_i is of class 1
    on U, by 3.1.11, pp. 220–221. *)
Lemma regularity_omega_first_class (q : nat) (V : set P) (G : P -> R^o)
    (U : set X) (f : X -> Y) (delta : R) (A : X -> S_m H R^o 2)
    (i : 'I_m) :
  federer_5_2_15_hypotheses q V G U f delta A ->
  norm_class GX GY U f 2 ->
  norm_class GX GH U (regularity_omega V G U f A [:: i]) 1.
Proof.
move=> hyp hf.
have [hq [_ [hG [hUo [_ [_ [_ [_ [hV _]]]]]]]]] := hyp.
have hG3 : norm_class GP GS V G 3 := norm_class_lower (hq : (3 <= q.+1)%N) hG.
have hG2 : norm_class GP GS V G 2 := norm_class_lower (isT : (2 <= 3)%N) hG3.
have hU y : U y -> norm_domain_interior NX U y.
  move=> hy; apply: (norm_domain_interior_neighbourhood GX U y).2.
  by move: hUo; rewrite openE=> hUo; exact: hUo y hy.
have hpsi : norm_class GX GP U (regularity_lift U f) 1 :=
  regularity_lift_class hU hf.
have hJ : norm_class GP hN2 V (J V G 2) 1.
  exact: (@norm_class_higher_derivative_field R 2 1 P R^o NP NS GP GS
    ZG evG ZNG hZG
    (fun j => @ContinuousMultilinear.space R j P (ZG 2%N) NP (ZNG 2%N) GP hN2)
    (fun j =>
      @ContinuousMultilinear.evaluation R j P (ZG 2%N) NP (ZNG 2%N) GP hN2)
    (fun j => @ContinuousMultilinear.norm R j P (ZG 2%N) NP (ZNG 2%N) GP hN2)
    (fun j => @ContinuousMultilinear.laws R j P (ZG 2%N) NP (ZNG 2%N) GP hN2)
    V G (J V G 2) hG3 (regularity_jet_fields hG2 (leqnn 2)).1).
have hJpsi : norm_class GX hN2 U (fun x => J V G 2 (regularity_lift U f x)) 1.
  exact: (norm_class_compose_on hV hpsi hJ).
have hDs : norm_class GX GY U (regularity_partial hY U f [:: i]) 1.
  exact: regularity_class_partial i hf.
have hei : norm_class GX GX U (fun _ => e i) 1 by apply: norm_class_constant.
have h0 : norm_class GX GH U (fun _ => (0 : H)) 1.
  by apply: norm_class_constant.
have hg : norm_class GX GP U
    (fun x => ((e i, regularity_partial hY U f [:: i] x), (0 : H))) 1.
  exact: (norm_class_inner_pair (norm_class_inner_pair hei hDs) h0).
have hc (p : I) : norm_class GX GS U
    (fun x => (regularity_omega_first V G U f i x (E p) : R^o)) 1.
  have h1 : norm_class GX GS U (fun x =>
      (regularity_first V G ((0, E p (e i)), 0) (regularity_lift U f x)
        : R^o)) 1.
    exact: (norm_class_compose_on hV hpsi
      (regularity_first_class _ (leqnn 1) hG2)).
  have h2 := @norm_class_bilinear R X (ZG 2%N) P R^o NX (ZNG 2%N) NP NS
    GX hN2 GP GS U _ _ _ 1
    (regularity_omega_class_bilinear ((0, 0), E p)) hJpsi hg.
  exact: (norm_class_subtract h1 h2).
have hsum := norm_class_finite_sum hU
  (fun p : I => norm_class_scalar_product (hc p)
    (norm_class_constant GX GH (E p) 1 hU)).
by apply: norm_class_domain_agreement _ hsum.
Qed.

End RegularityOmegaClass.
