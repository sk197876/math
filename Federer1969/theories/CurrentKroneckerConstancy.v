(** Federer (1969), 4.3.20, p. 463. The Kronecker index is
    the unique local coefficient of the signed top-degree image
    in a neighbourhood of zero. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  NormOpenDomainLaws CurrentSpaces CurrentBoundary EuclideanFundamentalCurrent CurrentWholeSupportClosed
  CurrentSupportLinearUnion CurrentSupportNegate CurrentSupportExtensionality
  CharacteristicBoundaryTwoSidedSupport TopCurrentComponentConstancy.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentKroneckerConstancy.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Local Notation X d := (R_n R d).
Local Notation N d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation M d := (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R d))).
Local Notation Full d := (@setT (X d)).
Local Notation hFull d := (fun (x : X d) (_ : True) => @norm_full_domain_interior R (X d) (N d) x).
Local Notation C n k := (@current_space R h2 n (Full n) (hFull n) k).
Local Notation Spt n k := (@current_support R h2 n (Full n) (hFull n) k).
Local Notation B n k := (@current_boundary R h2 n k (Full n) (hFull n)).
Local Notation E n := (@euclidean_fundamental_current R h2 n).

(** Source for [current_kronecker_local_coefficient_unique]:
    uniqueness of the constant in Federer 4.3.20, p. 463,
    since the original Euclidean fundamental current has full
    support by its Lebesgue density (4.1.7, pp. 355–356). *)
Lemma current_kronecker_local_coefficient_unique n (T : C n n) (a : X n) c d :
  ~ Spt n n (T-c*:E n) a -> ~ Spt n n (T-d*:E n) a -> c=d.
Proof.
move=> hc hd; case: (eqVneq c d)=> // he; exfalso.
have hNonzero : c-d != 0 by rewrite subr_eq0.
have hDiff : (c-d)*:E n = -(T-c*:E n) + (T-d*:E n).
  by rewrite scalerBl opprB [RHS]addrA subrK.
have hOff : ~ Spt n n ((c-d)*:E n) a.
  rewrite hDiff=> hx.
  have h := @current_support_linear_union R h2 n n (Full n) (hFull n) 1
    (-(T-c*:E n)) (T-d*:E n).
  rewrite scale1r current_support_negate in h.
  by case: (h a hx); [exact: hc|exact: hd].
have hFullAt := @fundamental_current_point_in_support R h2 n a.
have hS := @current_support_linear_union R h2 n n (Full n) (hFull n)
  (c-d)^-1 ((c-d)*:E n) 0.
rewrite scalerA mulVf // scale1r addr0 in hS.
case: (hS a hFullAt); first exact: hOff.
exact: ((@current_empty_support_iff_zero R h2 n n (Full n) (hFull n) 0).2 erefl a).
Qed.

(** Source for [current_kronecker_local_coefficient]: the local
    constancy in Federer 4.3.20, p. 463, by 4.1.7, p. 357.
    The degree-zero case uses the ordinary point current. *)
Theorem current_kronecker_local_coefficient n (T : C n n) (a : X n) :
  (match n as k return C k k -> X k -> Prop with
     | 0%N => fun _ _ => True
     | j.+1 => fun P x => ~ Spt j.+1 j (B j.+1 j P) x
   end T a) ->
  exists! c : R, ~ Spt n n (T-c*:E n) a.
Proof.
move=> hBd.
have hExist : exists c : R, ~ Spt n n (T-c*:E n) a.
  case: n T a hBd=> [|j] T a hBd.
  - have [c hC] := @zero_top_current_complement_component_constancy R h2 T set0
      (@closed0 (M 0)) a (fun h => h).
    exists c=> ha.
    exact (hC a ha (@connected_component_refl (M 0) (~` set0) a (fun h => h))).
  - pose D := Spt j.+1 j (B j.+1 j T).
    have hD : @closed (M j.+1) D := @current_whole_support_closed R h2 j.+1 j (hFull j.+1) (B j.+1 j T).
    have [c hC] := @top_current_complement_component_constancy R h2 j T D hD
      (@subset_refl _ D) a hBd.
    exists c=> hx.
    exact (hC a hx (@connected_component_refl (M j.+1) (~` D) a hBd)).
have [c hc] := hExist.
exists c; split=> // d hd.
exact: current_kronecker_local_coefficient_unique hc hd.
Qed.
End CurrentKroneckerConstancy.
