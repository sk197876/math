(** Federer (1969), 5.2.15, pp. 554–558: the regularity theorem,
    conditional on the assertion of 5.2.14, p. 552.

    The proof is Federer's induction on q (p. 558). The case q = 2 is
    [federer_5_2_15_q2_of_5_2_14]. For the step from q to q + 1, the
    hypotheses for q + 1 imply those for q, so that f belongs to the
    class C^(q,delta) of (7); by (8) each D_s f, s in Xi(m, q - 1),
    solves the linear system with coefficients A and right side
    Omega_s; [regularity_linear_local_jet] then puts D_s f in
    C^(2,delta), whence f is in C^(q+1,delta); finally
    [regularity_omega_conclusion] gives (8)–(10) for q + 1.

    The step uses the local Hölder classes of the coefficient maps
    y |-> <tau o sigma, A(y)>, of Omega_s and of D_s f, which follow
    from (1)–(6) for q + 1 and f in C^(q,delta) by the calculus of
    Hölder classes (Federer 3.1.11 and 5.2.1). This is the Prop
    [regularity_omega_holder_property]; the endpoint
    [federer_5_2_15_of_5_2_14_omega_holder] assumes it. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanHomInnerCharts InnerProductUP InnerNorm
  InnerMetric HilbertFormCompactness ProductInner ScalarInnerProduct
  RealNormUP NormMetric NormRegularity NormRegularityOperations SymmetricForms
  HolderConstant HolderConstantCalculus CurrentMapDifferential
  RegularityStatement RegularityJetPartials RegularityJetRecursion
  RegularityJetZero RegularityOmega RegularityLinearStep
  RegularityOmegaClasses RegularityEquationRestrict RegularityEquationAll
  Federer5215Q2Endpoint RegularityLinearBallData RegularityLinearLocalBall.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section RegularityJetTwoPartials.
Variables (R : realType) (m : nat) (W : lmodType R) (C : W -> W -> R).
Hypothesis hC : is_inner_product C.
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GW := (inner_norm_real_norm hC).
Local Notation T := (inner_metric_space hX).
Local Notation TW := (inner_metric_space hC).
Local Notation Dp := (regularity_partial hC).

(** Source for [regularity_class_partials_two]: Federer 3.1.11,
    pp. 219–223: if h is of class n on U and every D_s h, s in
    Xi(m, n), is of class 2, then h is of class n + 2. *)
Lemma regularity_class_partials_two (n : nat) (U : set X) (h : X -> W) :
  norm_class GX GW U h n ->
  (forall s : seq 'I_m, size s = n -> norm_class GX GW U (Dp U h s) 2) ->
  norm_class GX GW U h n.+2.
Proof.
elim: n h=> [|n ih] h hh hs.
  apply: (norm_class_domain_agreement (f := Dp U h [::])); last exact: hs.
  move=> x hx.
  by apply: (@regularity_partial_value R m W C hC U h [::] x (h x)); split.
apply: regularity_class_succ; first exact: norm_class_lower _ hh.
move=> i; apply: ih; first exact: regularity_class_partial.
move=> s hsz.
apply: (norm_class_domain_agreement (f := Dp U h (rcons s i))).
  move=> x hx; apply/esym.
  by apply: (@regularity_partial_rcons R m W C hC U h s i x)=> //;
    rewrite hsz.
by apply: hs; rewrite size_rcons hsz.
Qed.

(** Source for [regularity_holder_jet_partials_two]: Federer
    5.2.15(7), p. 554, with 3.1.11, p. 223: if h is of class n + 2 on U
    and every D_s h, s in Xi(m, n), belongs to C^(2,delta), then h
    belongs to C^(n+2,delta). *)
Lemma regularity_holder_jet_partials_two (n : nat) (U : set X)
    (h : X -> W) (delta : R) :
  norm_class GX GW U h n.+2 ->
  (forall s : seq 'I_m, size s = n ->
    is_holder_jet_class hC U (Dp U h s) 2 delta) ->
  is_holder_jet_class hC U h n.+2 delta.
Proof.
move=> hh hs; apply: regularity_holder_jet_class_partials=> //.
case=> [|b [|a t]] //= /eqP; rewrite !eqSS=> /eqP ht K hK hKU.
move: (hs t ht)=> /regularity_holder_jet_class_succ [_ hgi].
have [hab1 habH] := regularity_holder_jet_one_partial (hgi a).
apply: le_lt_trans (habH b K hK hKU); rewrite le_eqVlt; apply/orP; left.
apply/eqP; apply: holder_constant_agree=> x hx.
have hxU := hKU x hx.
rewrite (@regularity_partial_cons R m W C hC U h (a :: t) b x) /=; last first.
- exact: hxU.
- by rewrite ht.
apply: (@regularity_partial_agree R m W C hC U (Dp U h (a :: t))
  (Dp U (Dp U h t) [:: a]) b x)=> //.
  move=> y hy.
  by apply: (@regularity_partial_cons R m W C hC U h t a y)=> //;
    apply: norm_class_lower _ hh; rewrite ht.
apply: (norm_class_domain_agreement (f := Dp U (Dp U h t) [:: a])) hab1.
move=> y hy; apply/esym.
by apply: (@regularity_partial_cons R m W C hC U h t a y)=> //;
  apply: norm_class_lower _ hh; rewrite ht.
Qed.
End RegularityJetTwoPartials.

Section Federer5215.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation hS := (scalar_inner_productP R).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation hXY := (product_inner_productP hX hY).
Local Notation hP := (product_inner_productP hXY hH).
Local Notation P := ((X * Y) * H)%type.
Local Notation GP := (inner_norm_real_norm hP).
Local Notation GS := (@scalar_absolute_value_norm R).

(** Source for [regularity_omega_holder_property]: the local Hölder
    classes used in the inductive step of Federer 5.2.15, p. 558:
    under (1)–(6) for q + 1 and f in C^(q,delta) of (7), the coefficient
    maps y |-> <tau o sigma, A(y)> belong to C^(j,delta) for j <= q - 1,
    Omega_s to C^(j,delta) for 1 <= size s <= q - 1 and
    j <= q - size s, and D_s f to C^(j,delta) for size s <= q and
    j <= q - size s (Federer 3.1.11 and 5.2.1). *)
Definition regularity_omega_holder_property :=
  forall (q : nat) (V : set P) (G : P -> R^o) (U : set X) (f : X -> Y)
      (delta : R) (A : X -> S_m H R^o 2),
    (2 <= q)%N -> federer_5_2_15_hypotheses q.+1 V G U f delta A ->
    is_holder_jet_class hY U f q delta ->
    (forall (j : nat) (tau sigma : H), (j <= q.-1)%N ->
      is_holder_jet_class hS U (fun y => (A y [tuple tau; sigma] : R^o))
        j delta) /\
    (forall (s : seq 'I_m) (j : nat), (1 <= size s <= q.-1)%N ->
      (j <= q - size s)%N ->
      is_holder_jet_class hH U (regularity_omega V G U f A s) j delta) /\
    (forall (s : seq 'I_m) (j : nat), (size s <= q)%N ->
      (j <= q - size s)%N ->
      is_holder_jet_class hY U (regularity_partial hY U f s) j delta).

(** Source for [regularity_hypotheses_lower]: Federer 5.2.15(2),
    p. 554: the hypotheses for q + 1 imply those for q, q >= 2. *)
Lemma regularity_hypotheses_lower (q : nat) (V : set P) (G : P -> R^o)
    (U : set X) (f : X -> Y) (delta : R) (A : X -> S_m H R^o 2) :
  (2 <= q)%N -> federer_5_2_15_hypotheses q.+1 V G U f delta A ->
  federer_5_2_15_hypotheses q V G U f delta A.
Proof.
move=> hq [_ [hVo [hG rest]]]; split=> //; split=> //; split=> //.
exact: norm_class_lower (leqnSn _) hG.
Qed.

(** Source for [federer_5_2_15_of_5_2_14_omega_holder]: Federer
    5.2.15, pp. 554–558, assuming the assertion of 5.2.14, p. 552, and
    the local Hölder classes of [regularity_omega_holder_property]. *)
Theorem federer_5_2_15_of_5_2_14_omega_holder :
  federer_5_2_14_holds R m k -> regularity_omega_holder_property ->
  federer_5_2_15_statement R m k.
Proof.
move=> h5214 hprop.
suff hreg : forall (q : nat) (V : set P) (G : P -> R^o) (U : set X)
    (f : X -> Y) (delta : R) (A : X -> S_m H R^o 2),
    federer_5_2_15_hypotheses q V G U f delta A ->
    is_holder_jet_class hY U f q delta.
  move=> q V G U f delta A hyp; have hf := hreg q V G U f delta A hyp.
  split=> //; exists (regularity_omega V G U f A).
  exact: (@regularity_omega_conclusion R m k q V G U f delta A hyp hf.1).
elim=> [|q ih] V G U f delta A hyp; first by have := hyp.1.
have [hq2|hq] := leqP q 1.
  have hq : q = 1%N by apply/eqP; rewrite eqn_leq hq2; exact: hyp.1.
  by subst q; exact: (federer_5_2_15_q2_of_5_2_14 h5214 hyp).1.
have hq2 : (2 <= q)%N by [].
have hyp' := regularity_hypotheses_lower hq2 hyp.
have hfq := ih _ _ _ _ _ _ hyp'.
have [hA [hOm hDs]] := hprop q V G U f delta A hq2 hyp hfq.
have [_ [_ [_ [hUo [_ [hd0 [hd1 [_ [_ [_ [_ hEll]]]]]]]]]]] := hyp.
have hq1 : q = q.-1.+1 by rewrite prednK // ltnW.
have h2 (s : seq 'I_m) : size s = q.-1 ->
    is_holder_jet_class hY U (regularity_partial hY U f s) 2 delta.
  move=> hs.
  have hs1 : (1 <= size s <= q.-1)%N.
    by rewrite hs leqnn andbT -ltnS -hq1.
  have hsq : (1 <= q - size s)%N by rewrite hs subn_gt0 {2}hq1 ltnSn.
  apply: regularity_linear_local_jet h5214 hd0 hd1 hUo hEll _ _ _ _ _.
  - by move=> tau sigma; apply: hA.
  - by move=> tau sigma; apply: hA; rewrite -ltnS -hq1.
  - exact: hOm hs1 hsq.
  - by apply: hDs hsq; rewrite hs leq_pred.
  exact: (@regularity_omega_weak_equation R m k q V G U f delta A hyp'
    hfq.1 s hs1).
rewrite hq1; apply: regularity_holder_jet_partials_two; last exact: h2.
apply: regularity_class_partials_two.
  by apply: norm_class_lower hfq.1; exact: leq_pred.
by move=> s hs; exact: (h2 s hs).1.
Qed.
End Federer5215.
