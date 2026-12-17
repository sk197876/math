(** Federer (1969), 4.1.7, p. 359. Equal presentations of the
    open domains and the degree give the same support-proper
    pushforward. These identities apply to the Cartesian swap
    in 4.1.8, p. 361, including noncompact currents. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormRegularity InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct CurrentSpaces
  CurrentDomainTransport CurrentDegreeTransport CurrentDegreeTransportIdentity
  CurrentPushforwardSealed CurrentPushforwardCongruence CurrentProperSupport.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentProperMapTransport.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables m n : nat.
Local Notation X i := (R_n R i).
Local Notation N i := (inner_norm (@euclidean_inner_productP R i)).
Local Notation hN i := (inner_norm_real_norm (@euclidean_inner_productP R i)).
Local Notation O i U := (forall x, (U)%function x -> norm_domain_interior (N i) (U)%function x).
Local Notation C i U hU k := (@current_space R h2 i U hU k).
Variables (U : set (X m)) (V : set (X n)).
Hypotheses (hU : O m U) (hV : O n V).
Variable f : X m -> X n.
Hypotheses (hI : forall x, U x -> V (f x)) (hF : norm_class_all_orders (hN m) (hN n) U f).
Local Notation Proper k T := (@is_current_proper_on_support R h2 m n k U hU V T f hI).
Local Notation Push k T hp := (@CurrentPushforward.value R h2 m n k U V hU hV T f hI hF hp).

(** Source for [current_proper_map_degree_transport]: degree
    identification of the original pushforward in Federer 4.1.7,
    p. 359, as used in the product formula of 4.1.8, p. 361. *)
Lemma current_proper_map_degree_transport k l (e : k=l) (T : C m U hU k)
    (hT : Proper k T)
    (hS : Proper l (@current_degree_transport R h2 m U hU k l e T)) :
  @current_degree_transport R h2 n V hV k l e (Push k T hT) =
  Push l (@current_degree_transport R h2 m U hU k l e T) hS.
Proof.
case: l / e in hS *.
rewrite [LHS]current_degree_transport_identity.
apply: current_pushforward_current_congruence.
by rewrite current_degree_transport_identity.
Qed.

(** Source for [current_proper_map_domain_transport]: the
    same source and target support-proper image in Federer
    4.1.7, p. 359, under the ambient Cartesian presentations. *)
Lemma current_proper_map_domain_transport (U' : set (X m)) (V' : set (X n))
    (hU' : O m U') (hV' : O n V') (eU : U=U') (eV : V=V')
    (hI' : forall x, U' x -> V' (f x)) (hF' : norm_class_all_orders (hN m) (hN n) U' f)
    k (T : C m U hU k) (hT : Proper k T)
    (hT' : @is_current_proper_on_support R h2 m n k U' hU' V'
      (@current_domain_transport R h2 m U hU U' eU hU' k T) f hI') :
  @current_domain_transport R h2 n V hV V' eV hV' k (Push k T hT) =
  @CurrentPushforward.value R h2 m n k U' V' hU' hV'
    (@current_domain_transport R h2 m U hU U' eU hU' k T) f hI' hF' hT'.
Proof.
subst U'; subst V'.
have e1 : hU'=hU := Prop_irrelevance _ _; subst hU'.
have e2 : hV'=hV := Prop_irrelevance _ _; subst hV'.
have e3 : hI'=hI := Prop_irrelevance _ _; subst hI'.
have e4 : hF'=hF := Prop_irrelevance _ _; subst hF'.
rewrite [LHS]current_domain_transport_refl.
apply: current_pushforward_current_congruence.
by rewrite current_domain_transport_refl.
Qed.
End CurrentProperMapTransport.
