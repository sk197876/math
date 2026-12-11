(** Federer (1969), 4.1.31, p.391:
    the actual characteristic current of
    a nonempty open Euclidean set is
    nonzero. Restriction to that original
    open set equals its fundamental current
    on every original test, by the
    earlier characteristic-interior action law. *)
From mathcomp Require Import all_boot all_order all_algebra
  functions classical_sets reals topology.
From Federer Require Import CurrentOpenConstantDensity
  Hom Bilinear RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws NormBoundedLinearTopology
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentSpaces CurrentEvaluation CurrentSupportGeometry CurrentOpenRestriction
  CurrentCharacteristicInteriorAgreement EuclideanCharacteristicCurrent
  EuclideanFundamentalCurrent EuclideanFundamentalCurrentNonzero
  EuclideanDistributionMeasureContext EuclideanLebesgueDimensions MeasureUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_characteristic_open_nonzero]:
    the nonzero top current used in
    the Gauss–Green argument of 4.1.31,
    p.391. The measurable-set proof is
    arbitrary, and no boundedness, finite
    perimeter, normality or mass hypothesis
    is needed for nonzeroness. *)
Theorem current_characteristic_open_nonzero (R:realType)
    (h2:(1+1:R)!=0) n (A:set (R_n R n))
    (hA:measure_measurable (@euclidean_lebesgue_measure R n) A):
  @open (real_norm_metric_space
    (inner_norm_real_norm (@euclidean_inner_productP R n))) A ->
  (exists x,A x) ->
  @euclidean_characteristic_current R h2 n A hA<>0.
Proof.
move=>hOpen hNonempty hZero.
pose X:=R_n R n.
pose N:=inner_norm (@euclidean_inner_productP R n).
pose hN:=inner_norm_real_norm (@euclidean_inner_productP R n).
pose Full:=fun _:X=>True.
pose hFull:=fun (x:X) (_:True)=>norm_full_domain_interior N x.
have hDomain:forall x,A x->norm_domain_interior N A x.
  move=>x hx;apply:(@norm_domain_interior_neighbourhood R X N hN A x).2.
  exact:open_nbhs_nbhs (conj hOpen hx).
pose restriction:=@current_open_restriction R h2 n n A Full
  hDomain hFull (fun _ _=>Logic.I).
have hAgreement:restriction (@euclidean_characteristic_current R h2 n A hA)=
    @euclidean_fundamental_current_open R h2 n A hDomain.
  apply:(@current_values_extensional R h2 n n A hDomain)=>phi.
  apply:(@current_characteristic_interior_test_agreement R h2 n
    A hDomain A hA A (fun _ hx=>hx) phi).
  by move=>x hx;exact:hx.1.
have hRestrictedZero:restriction
    (@euclidean_characteristic_current R h2 n A hA)=0.
  by rewrite hZero (lin0 (hom_linear restriction)).
apply:(@euclidean_fundamental_current_open_nonzero R h2 n A hDomain hNonempty).
by rewrite -hAgreement.
Qed.
