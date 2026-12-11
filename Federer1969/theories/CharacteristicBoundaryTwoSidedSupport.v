(** Federer 4.1.26, p. 384, and 4.1.31(2), pp. 389–390. If every
    neighbourhood meets both the exterior of A and the exterior of its
    complement, the boundary of the characteristic current of A has
    support there. The local constancy theorem 4.1.7, p. 357, proves
    this without regularity of the boundary or finite perimeter. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  NormBoundedLinearTopology NormOpenComponents InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct CurrentWholeSupportClosed CurrentSpaces
  CurrentBoundary CurrentSupportExtensionality CurrentOpenRestriction CurrentOpenRestrictionSupport
  CurrentOpenConstantDensity EuclideanFundamentalCurrent EuclideanFundamentalCurrentNonzero
  EuclideanCharacteristicCurrent CurrentCharacteristicComplement CurrentCharacteristicSupportClosure
  CurrentSupportLinearUnion TopCurrentComponentConstancy MeasureUP MeasureFiniteClosure EuclideanLebesgueDimensions
  CoveringFamilyUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section FullSupport.
Variable R : realType.
Variable h2 : (1+1:R)!=0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (fun _:X => True).
Local Notation hFull := (fun x (_:True) => norm_full_domain_interior NX x).

(** Source for [full_current_support_complement_open]: the complement
    of the support in 4.1.1, pp. 344–345, is the union of annihilation
    neighbourhoods, here in the whole Euclidean domain. *)
Lemma full_current_support_complement_open d (T:@current_space R h2 n Full hFull d) :
  @open XT (~` @current_support R h2 n Full hFull d T).
Proof.
exact: closed_openC (@current_whole_support_closed R h2 n d hFull T).
Qed.

(** Source for [fundamental_current_point_in_support]: every Euclidean
    point lies in the support of E^n in 4.1.7, p. 357. Its restriction
    to any nonempty open neighbourhood is the nonzero current E^n there. *)
Lemma fundamental_current_point_in_support (x:X) :
  @current_support R h2 n Full hFull n (@euclidean_fundamental_current R h2 n) x.
Proof.
apply:contrapT => hNo.
pose F := @euclidean_fundamental_current R h2 n.
pose W := ~` @current_support R h2 n Full hFull n F.
have hOpen : @open XT W := @full_current_support_complement_open n F.
have hW (z:X) (hz:W z) : norm_domain_interior NX W z.
  apply: (@norm_domain_interior_neighbourhood R X NX hNX W z).2.
  exact: open_nbhs_nbhs (conj hOpen hz).
apply: (@euclidean_fundamental_current_open_nonzero R h2 n W hW (ex_intro _ x hNo)).
rewrite euclidean_fundamental_current_open_restriction.
apply: (@current_empty_support_iff_zero R h2 n n W hW _).1.
rewrite current_open_restriction_support; by move=> z [hz hd]; exact: hz hd.
Qed.
End FullSupport.

Section Boundary.
Variable R : realType.
Variable h2 : (1+1:R)!=0.
Variable p : nat.
Local Notation n := p.+1.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (fun _:X => True).
Local Notation hFull := (fun x (_:True) => norm_full_domain_interior NX x).
Local Notation support d := (@current_support R h2 n Full hFull d).
Local Notation E := (@euclidean_fundamental_current R h2 n).
Variable A:set X.
Hypothesis hA:measure_measurable (@euclidean_lebesgue_measure R n) A.
Local Notation TA := (@euclidean_characteristic_current R h2 n A hA).
Local Notation S := (support p (@current_boundary R h2 n p Full hFull TA)).

(** Source for [characteristic_boundary_two_sided_support]: the
    inclusion spt(boundary(E^n restricted to A)) in Bdry A of 4.1.26,
    p. 384, is an equality at every point whose neighbourhoods meet
    the interiors of both sides, by the constancy assertion on p. 357. *)
Theorem characteristic_boundary_two_sided_support x :
  (forall W:set XT,open W -> W x ->
    (exists u,W u /\ ~(@closure XT A) u) /\
    (exists v,W v /\ ~(@closure XT (~` A)) v)) -> S x.
Proof.
move=> hCross; apply:contrapT => hx.
have hOpen := @full_current_support_complement_open R h2 n p (@current_boundary R h2 n p Full hFull TA).
have hClosed := open_closedC hOpen; rewrite setCK in hClosed.
pose C := @connected_component XT (~` S) x.
have hCopen := @norm_open_components_open R X NX hNX (~` S) x hOpen.
have [c hC] := @top_current_complement_component_constancy R h2 p TA S hClosed
  (fun z hz=>hz) x hx.
have [[u [hu hOut]] [v [hv hIn]]] := hCross C hCopen (connected_component_refl hx).
have huA : ~support n TA u.
  move=>hs; exact: hOut (@euclidean_characteristic_current_support_closure R h2 n A hA u hs).
pose hAc := @measure_measurable_complement R X (@euclidean_lebesgue_measure R n) A hA.
pose TC := @euclidean_characteristic_current R h2 n (~` A) hAc.
have hvAc : ~support n TC v.
  move=>hs; exact: hIn (@euclidean_characteristic_current_support_closure R h2 n (~` A) hAc v hs).
have hZero : c=0.
  case: (eqVneq c 0) => [//|hc].
  have hE := @fundamental_current_point_in_support R h2 n u.
  have hUnion := @current_support_linear_union R h2 n n Full hFull c^-1 (c*:E) 0.
  rewrite scalerA (mulVf hc) scale1r addr0 in hUnion.
  have hScaled : support n (c*:E) u.
    case: (hUnion u hE) => [hs|hs]; first exact hs.
    exact: False_ind _ ((@current_empty_support_iff_zero R h2 n n Full hFull 0).2 (erefl _) u hs).
  have hDiff := @current_support_linear_union R h2 n n Full hFull (-1) (TA-c*:E) TA.
  rewrite scaleN1r opprB subrK in hDiff.
  case: (hDiff u hScaled) => hs; [exact: False_ind _ (hC u hs hu)|exact: False_ind _ (huA hs)].
rewrite hZero scale0r subr0 in hC.
have hSum := @current_support_linear_union R h2 n n Full hFull 1 TA TC.
rewrite scale1r (@euclidean_characteristic_current_complement_sum R h2 n A hA hAc) in hSum.
case: (hSum v (@fundamental_current_point_in_support R h2 n v)) => hs.
- exact: hC v hs hv.
- exact: hvAc hs.
Qed.
End Boundary.
