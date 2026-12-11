(** Federer (1969), 5.2.15(8)–(10), p. 554, with the induction of the
    proof on p. 558: if f is of class q on U, then for every s with
    1 <= size s <= q - 1 the map Omega_s is of class q - size s and
      B(D D_s f, D theta) = (Omega_s, D theta)_U
    for every test theta in D(U, R^(n-m)). The case s = (i) is
    [regularity_omega_equation_first]; the step from s to (s, i) is
    [regularity_linear_equation_step] with g = D_s f and Omega = Omega_s,
    since D_i D_s f = D_(s, i) f by the symmetry of D^(size s + 1) f
    (3.1.11, p. 222). The identities (9) and (10) hold by construction
    ([regularity_omega_first_value], [regularity_omega_step_value]).
    Hence the family Omega_s satisfies all of (8)–(10) once f is known
    to be of class q. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanHomInnerCharts InnerProductUP InnerNorm
  InnerMetric InnerNormTopologyAdapters HilbertFormCompactness ProductInner
  ScalarInnerProduct RealNormUP NormMetric NormBoundedLinearTopology
  NormDifferentialUP NormRegularity
  NormRegularityOperations SymmetricForms CurrentMapDifferential MeasureUP
  MeasureIntegralUP MeasureSubsetIntegral MeasureRestriction
  RestrictedIntegralIdentity RealSubsetIntegralGraph SummableRealFunctionUP
  BorelRegularMeasureUP PartialFunctionUP PartialFunctionBasic
  EuclideanLebesgueDimensions EllipticL2 EllipticPairingGraphs
  EllipticSystemForms RegularityStatement RegularityJetPartials
  RegularityJetRecursion RegularityOmega RegularityEquationByParts
  RegularityEquationRestrict RegularityHolderTwoLocal RegularityLinearStep
  RegularityOmegaClasses RegularityOmegaOrder.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section RegularityEquationAll.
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
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation GSi := (inner_norm_real_norm hS).
Local Notation T := (inner_metric_space hX).
Local Notation NT := (real_norm_metric_space GX).
Local Notation TH := (inner_metric_space hH).
Local Notation hXY := (product_inner_productP hX hY).
Local Notation hP := (product_inner_productP hXY hH).
Local Notation P := ((X * Y) * H)%type.
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hm := (euclidean_lebesgue_is_measure R m).
Local Notation D := (@current_map_differential R m k).
Local Notation Ht g := (partial_function_total (fun x : T => (g x : TH))).

(** Source for [regularity_weak_equation_pairing]: Federer 2.4.10,
    p. 85, and 5.2.1, p. 532: on an open set U the integral over U of
    S . D theta is the pairing (S, D theta) for the restriction of L^m
    to U, the form of 5.2.15(8), p. 554. *)
Lemma regularity_weak_equation_pairing (U : set X) (A : X -> S_m H R^o 2)
    (S : X -> H) (g : X -> Y) :
  @open NT U ->
  (regularity_weak_equation U A S g <->
   forall theta : X -> Y, is_elliptic_system_test U theta ->
     exists a : R,
       is_elliptic_energy U A (D U g) (D U theta) a /\
       elliptic_l2_pairing (measure_restrict mu [set x : T | U x]) Q
         (Ht S) (Ht (D U theta)) a%:E).
Proof.
move=> hUo.
have hUm : measure_measurable mu [set x : T | U x].
  apply: (borel_regular_open_measurable (euclidean_lebesgue_borel_regular R m)).
  exact: (inner_norm_openP hX U).2 hUo.
split=> hEq th hT; have [a [ha hp]] := hEq th hT; exists a; split=> //.
  apply/elliptic_total_pairing_integral_iff.
  by apply/(restricted_integral_zero_extension_iff hm _ _ hUm).
have hp' := (elliptic_total_pairing_integral_iff _ _ _ _ _).1 hp.
exact: (restricted_integral_zero_extension_iff hm _ _ hUm).1 hp'.
Qed.

(** Source for [regularity_weak_equation_agree]: Federer 3.1.1, p. 209:
    the weak equation on U depends only on the values of g on U. *)
Lemma regularity_weak_equation_agree (U : set X) (A : X -> S_m H R^o 2)
    (S : X -> H) (g1 g2 : X -> Y) :
  (forall x, U x -> g1 x = g2 x) -> norm_class GX GY U g1 1 ->
  regularity_weak_equation U A S g1 -> regularity_weak_equation U A S g2.
Proof.
move=> h12 hg hEq th hT; have [a [ha hp]] := hEq th hT; exists a; split=> //.
pose F1 x := elliptic_form_value (A x) (D U g1 x) (D U th x).
pose F2 x := elliptic_form_value (A x) (D U g2 x) (D U th x).
pose G x := if pselect (U x) then F1 x else 0.
have hoff x : ~ [set x : T | U x] x -> G x = 0.
  by move=> hx; rewrite /G; case: pselect.
have hon1 x : [set x : T | U x] x -> G x = F1 x.
  by move=> hx; rewrite /G; case: pselect.
have hon2 x : [set x : T | U x] x -> G x = F2 x.
  move=> hx; rewrite /G; case: pselect=> // hx'.
  by rewrite /F1 /F2 (regularity_differential_agree_value hg h12 hx).
have hG := (@real_subset_integral_total R T mu _ _ G _ hon1 hoff).1 ha.
exact: (@real_subset_integral_total R T mu _ _ G _ hon2 hoff).2 hG.
Qed.

Variables (q : nat) (V : set P) (G : P -> R^o) (U : set X) (f : X -> Y)
  (delta : R) (A : X -> S_m H R^o 2).
Hypothesis hyp : federer_5_2_15_hypotheses q V G U f delta A.
Hypothesis hf : norm_class GX GY U f q.
Local Notation Ds := (regularity_partial hY U f).
Local Notation Om := (regularity_omega V G U f A).

Let hUo : @open NT U := hyp.2.2.2.1.
Let hU y : U y -> norm_domain_interior NX U y.
Proof.
move=> hy; apply: (norm_domain_interior_neighbourhood GX U y).2.
by move: hUo; rewrite openE=> hUo'; exact: hUo' y hy.
Qed.

(** Source for [regularity_omega_weak_equation]: Federer 5.2.15(8),
    p. 554, in the form of [regularity_weak_equation], by induction on
    s as on p. 558. *)
Lemma regularity_omega_weak_equation (s : seq 'I_m) :
  (1 <= size s <= q.-1)%N -> regularity_weak_equation U A (Om s) (Ds s).
Proof.
have hq : (2 <= q)%N := hyp.1.
have hf2 : norm_class GX GY U f 2 := norm_class_lower hq hf.
elim/last_ind: s=> [|s i ih] //; rewrite size_rcons=> /andP [_ hsz].
have [->|hs] := eqVneq s [::].
  apply/(regularity_weak_equation_pairing _ _ _ hUo)=> th hT.
  exact: regularity_omega_equation_first hyp hf2 i th hT.
have hs0 : (0 < size s)%N by rewrite lt0n size_eq0.
have hsq : ((size s).+2 <= q)%N.
  by rewrite -(prednK (leq_trans (isT : (0 < 2)%N) hq)) ltnS.
have hDs2 : norm_class GX GY U (Ds s) 2.
  apply: regularity_partial_seq_class; apply: norm_class_lower hf.
  by rewrite addn2.
have hA1 tau sigma : norm_class GX GSi U
    (fun y => (A y [tuple tau; sigma] : R^o)) 1.
  apply: norm_class_lower (regularity_coefficient_class hyp hf tau sigma).
  by rewrite -ltnS (prednK (leq_trans (isT : (0 < 2)%N) hq)).
have hOm1 : norm_class GX GH U (Om s) 1.
  apply: norm_class_lower (regularity_omega_class hyp hf _); last first.
    by rewrite hs0 /=; exact: leq_trans (leqnSn _) hsz.
  by rewrite subn_gt0; exact: leq_trans (leqnSn _) hsq.
have hEq := regularity_linear_equation_step i hU hDs2 hA1 hOm1
  (ih (introT andP (conj hs0 (leq_trans (leqnSn _) hsz)))).
rewrite -(regularity_omega_rcons_linear V G U f A i hs0) in hEq.
apply: (regularity_weak_equation_agree _ (regularity_class_partial i hDs2)
  hEq)=> x hx.
have hfs : norm_class GX GY U f (size s).+1.
  by apply: norm_class_lower hf; exact: ltnW.
rewrite -(regularity_partial_cons i hfs hx).
apply: (regularity_partial_perm (k := (size s).+1))=> //.
by rewrite perm_sym perm_rcons.
Qed.

(** Source for [regularity_omega_equation]: Federer 5.2.15(8), p. 554:
    for f of class q on U and 1 <= size s <= q - 1, Omega_s is of class
    q - size s on U and B(D D_s f, D theta) = (Omega_s, D theta)_U for
    every test theta. *)
Theorem regularity_omega_equation (s : seq 'I_m) :
  (1 <= size s <= q.-1)%N ->
  norm_class GX GH U (Om s) (q - size s) /\
  forall theta : X -> Y, is_elliptic_system_test U theta ->
    exists a : R,
      is_elliptic_energy U A (D U (Ds s)) (D U theta) a /\
      elliptic_l2_pairing (measure_restrict mu [set x : T | U x]) Q
        (Ht (Om s)) (Ht (D U theta)) a%:E.
Proof.
move=> hs; split; first exact (regularity_omega_class hyp hf hs).
exact/(regularity_weak_equation_pairing _ _ _ hUo)/
  regularity_omega_weak_equation.
Qed.

(** Source for [regularity_omega_conclusion]: Federer 5.2.15(8)–(10),
    p. 554: when f is of class q on U, the family Omega_s satisfies the
    conclusions (8)–(10) (with the class of (8); see the divergence
    recorded in [RegularityStatement]). *)
Theorem regularity_omega_conclusion : federer_5_2_15_omega q V G U f A Om.
Proof.
have hq : (2 <= q)%N := hyp.1.
split; first by move=> s hs; exact: regularity_omega_equation.
split; first by move=> i x sigma hx; exact: regularity_omega_first_value.
move=> s i x sigma /andP [hs _] hx.
apply: regularity_omega_step_value=> // tau sigma'.
apply: norm_class_lower (regularity_coefficient_class hyp hf tau sigma').
by rewrite -ltnS (prednK (leq_trans (isT : (0 < 2)%N) hq)).
Qed.
End RegularityEquationAll.
