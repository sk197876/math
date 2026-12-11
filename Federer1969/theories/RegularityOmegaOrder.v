(** Federer (1969), 5.2.15(8)–(10), p. 554: the classes of the
    coefficients and of the maps Omega_s when f is of class q on U.
    With psi(x) = [x, f(x), Df(x)] of class q - 1 and G of class q + 1:
    - <tau o sigma, A(y)> = <(0, 0, tau) o (0, 0, sigma), D^2 G(psi(y))>
      is of class q - 1 on U, by (5) and 3.1.11, p. 221;
    - Omega_i(x) = sum_p c_p(x) E_p with
        c_p(x) = <(0, E_p(e_i), 0), DG(psi(x))>
                 - <(0, 0, E_p) o (e_i, D_i f(x), 0), D^2 G(psi(x))>
      is of class q - 1 on U;
    - by (10) and [regularity_linear_omega_step_class], Omega_s is of
      class q - size s on U for 1 <= size s <= q - 1, which is the
      class asserted in (8). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import Hom Bilinear TensorUP GrassmannAbbreviations
  FiniteCoordinates FieldCoordinateFunctional EuclideanInnerProduct
  EuclideanCoordinateTopology
  EuclideanHomInnerCharts EuclideanRankOneInner InnerProductUP InnerNorm
  InnerMetric InnerNormTopologyAdapters HilbertFormCompactness ProductInner
  ProductInnerPairRegularity ScalarInnerProduct RealNormUP NormMetric
  NormBoundedLinearTopology NormDifferentialUP NormRegularity
  NormRegularityOperations NormRegularityLinearMaps NormRegularityBilinear
  NormRegularityFiniteSum SymmetricForms EllipticSystemForms
  EllipticSymbolOperator FrozenCoefficientRemainder ClassOneWeakHarmonic
  CurrentMapDifferential RegularityStatement RegularityJetPartials
  RegularityJetRecursion RegularityQ2Data RegularityOmega
  RegularityLiftCalculus RegularityLinearCalculus RegularityLinearStep
  RegularityOmegaClasses.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section RegularityOmegaOrder.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation hS := (scalar_inner_productP R).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation GSi := (inner_norm_real_norm hS).
Local Notation NT := (real_norm_metric_space GX).
Local Notation hXY := (product_inner_productP hX hY).
Local Notation hP := (product_inner_productP hXY hH).
Local Notation P := ((X * Y) * H)%type.
Local Notation GP := (inner_norm_real_norm hP).
Local Notation NS := (fun t : R^o => `|t|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation e := (@coordinate_basis R m).
Local Notation ey := (@coordinate_basis R k).
Local Notation I := ('I_m * 'I_k)%type.
Local Notation E := (fun q : I => euclidean_rank_one_hom (e q.1) (ey q.2)).
Local Notation Pc j := (@field_coordinate_functional R k j).

Local Lemma order_pair_split (v : X) (y : Y) :
  ((v, y), 0) = ((v, 0), 0) + ((0, y), 0) :> P.
Proof.
change ((v, y, (0 : H)) = ((v + 0, 0 + y), (0 : H) + 0) :> P).
by rewrite addr0 add0r addr0.
Qed.

Local Lemma order_pairY_linear : linear (fun y : Y => ((0, y), 0) : P).
Proof.
move=> a x y.
change (((0 : X), a *: x + y, (0 : H)) =
  ((a *: (0 : X) + 0, a *: x + y), a *: (0 : H) + 0) :> P).
by rewrite !scaler0 !addr0.
Qed.

(** Source for [regularity_second_slot_expand]: Federer 1.10.1,
    pp. 43–44: <w o (v, y, 0), D^2 G(z)> is linear in y. *)
Lemma regularity_second_slot_expand (V : set P) (G : P -> R^o)
    (z w : P) (v : X) (y : Y) :
  regularity_second V G w ((v, y), 0) z =
    regularity_second V G w ((v, 0), 0) z +
    \sum_(j < k) y j * regularity_second V G w ((0, ey j), 0) z.
Proof.
have hl2 := (regularity_second_bilinear V G z).2 w.
have hl : linear (fun y : Y => (regularity_second V G w ((0, y), 0) z : R^o)).
  by move=> a x x'; rewrite order_pairY_linear (linD hl2) (linZ hl2).
rewrite order_pair_split (linD hl2); congr (_ + _).
rewrite -[in LHS](euclidean_coordinate_expansion y) (linear_fun_sum hl).
by apply: eq_bigr=> j _; rewrite (linZ hl).
Qed.

Variables (q : nat) (V : set P) (G : P -> R^o) (U : set X) (f : X -> Y)
  (delta : R) (A : X -> S_m H R^o 2).
Hypothesis hyp : federer_5_2_15_hypotheses q V G U f delta A.
Hypothesis hf : norm_class GX GY U f q.
Local Notation psi := (regularity_lift U f).
Local Notation Ds := (regularity_partial hY U f).

Let hq : (2 <= q)%N := hyp.1.
Let hq1 : q.-1.+1 = q := prednK (leq_trans (isT : (0 < 2)%N) hq).
Let hU y : U y -> norm_domain_interior NX U y.
Proof.
have [_ [_ [_ [hUo _]]]] := hyp.
move=> hy; apply: (norm_domain_interior_neighbourhood GX U y).2.
by move: hUo; rewrite openE=> hUo; exact: hUo y hy.
Qed.
Let hfq : norm_class GX GY U f q.-1.+1.
Proof. by rewrite hq1. Qed.
Let hpsi : norm_class GX GP U psi q.-1 := regularity_lift_class_order hU hfq.
Let hV : forall x, U x -> V (psi x) := hyp.2.2.2.2.2.2.2.2.1.
Let hG2 : norm_class GP GS V G q.-1.+2.
Proof. by rewrite hq1; exact: hyp.2.2.1. Qed.

Let hsecond (w1 w2 : P) :
  norm_class GX GS U (fun x => (regularity_second V G w1 w2 (psi x) : R^o))
    q.-1.
Proof.
exact: norm_class_compose_on hV hpsi (regularity_second_class _ _ hG2).
Qed.

(** Source for [regularity_coefficient_class]: Federer 5.2.15(5),
    p. 554, and 3.1.11, p. 221: the maps y |-> <tau o sigma, A(y)> are
    of class q - 1 on U. *)
Lemma regularity_coefficient_class (tau sigma : H) :
  norm_class GX GSi U (fun y => (A y [tuple tau; sigma] : R^o)) q.-1.
Proof.
apply/regularity_scalar_class.
apply: (norm_class_domain_agreement _ (hsecond ((0, 0), tau) ((0, 0), sigma))).
by move=> x hx; rewrite (hyp.2.2.2.2.2.2.2.2.2.2.1 x hx).
Qed.

(** Source for [regularity_omega_first_order]: Federer 5.2.15(8)–(9),
    p. 554: Omega_i is of class q - 1 on U, by 3.1.11, pp. 220–221. *)
Lemma regularity_omega_first_order (i : 'I_m) :
  norm_class GX GH U (regularity_omega V G U f A [:: i]) q.-1.
Proof.
have hq2 : (1 <= q.-1)%N by rewrite -ltnS hq1.
have hG1 : norm_class GP GS V G q.-1.+1.
  by apply: norm_class_lower hG2; exact: leqnSn.
have hcoord j : norm_class GX GS U (fun x => (Ds [:: i] x j : R^o)) q.-1.
  exact: (@norm_class_postcompose_linear R X Y R^o NX (inner_norm hY) NS GX
    GY GS U (Ds [:: i]) (Pc j) q.-1 (elliptic_coordinate_bounded R j)
    (regularity_class_partial i hfq)).
have hc (p : I) : norm_class GX GS U
    (fun x => (regularity_omega_first V G U f i x (E p) : R^o)) q.-1.
  pose w := ((0, 0), E p) : P.
  have h1 : norm_class GX GS U (fun x =>
      (regularity_first V G ((0, E p (e i)), 0) (psi x) : R^o)) q.-1.
    exact: (norm_class_compose_on hV hpsi
      (regularity_first_class _ hq2 hG1)).
  have h2 := norm_class_add (hsecond w ((e i, 0), 0))
    (norm_class_finite_sum hU (fun j => norm_class_scalar_product (hcoord j)
      (hsecond w ((0, ey j), 0)))).
  apply: (norm_class_domain_agreement _ (norm_class_subtract h1 h2)).
  move=> x _; rewrite /regularity_omega_first.
  by rewrite (regularity_second_slot_expand _ _ _ _ (e i) (Ds [:: i] x)).
have hsum := norm_class_finite_sum hU
  (fun p : I => norm_class_scalar_product (hc p)
    (norm_class_constant GX GH (E p) q.-1 hU)).
by apply: norm_class_domain_agreement _ hsum.
Qed.

(** Source for [regularity_omega_class]: Federer 5.2.15(8) and (10),
    p. 554: Omega_s is of class q - size s on U whenever
    1 <= size s <= q - 1. *)
Lemma regularity_omega_class (s : seq 'I_m) :
  (1 <= size s <= q.-1)%N ->
  norm_class GX GH U (regularity_omega V G U f A s) (q - size s).
Proof.
elim/last_ind: s=> [|s i ih] //; rewrite size_rcons=> /andP [_ hsz].
have [->|hs] := eqVneq s [::].
  by rewrite subn1; exact: regularity_omega_first_order.
have hs0 : (0 < size s)%N by rewrite lt0n size_eq0.
have hsq : (size s < q)%N := leq_trans hsz (leq_pred q).
rewrite (regularity_omega_rcons_linear V G U f A i hs0).
apply: regularity_linear_omega_step_class=> //.
- move=> tau sigma; rewrite subnSK //.
  apply: norm_class_lower (regularity_coefficient_class tau sigma).
  by rewrite -subn1 leq_sub2l.
- rewrite subnSK //; apply: regularity_partial_seq_class.
  by rewrite subnKC // ltnW.
- rewrite subnSK //; apply: ih; rewrite hs0 /=.
  exact: leq_trans (leqnSn _) hsz.
Qed.
End RegularityOmegaOrder.
