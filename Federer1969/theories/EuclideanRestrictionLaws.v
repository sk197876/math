(** Federer (1969), 4.1.32, p. 393: the actual
    Euclidean restricted current is represented, and depends
    only on its restricting set, not its measurability proof.
    These are adapters for the finite-cut argument using the
    already registered operations of 4.1.7–4.1.8.
     *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct CurrentSpaces CurrentIntegrationCriterion
  EuclideanLebesgueDimensions EuclideanCharacteristicRestriction MeasureUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [euclidean_restricted_current_representable]: the
    original E^m restricted to any measurable set is represented
    by integration, supporting the finite cuts of 4.1.32, p. 393. *)
Theorem euclidean_restricted_current_representable (R:realType)
    (h2:(1+1:R)!=0) m (B:set (R_n R m))
    (hB:measure_measurable (@euclidean_lebesgue_measure R m) B):
  @is_integration_representable_current R h2 m m (fun _=>True)
    (fun (x:R_n R m) (_:True)=>@norm_full_domain_interior R (R_n R m)
      (inner_norm (@euclidean_inner_productP R m)) x)
    (@euclidean_fundamental_restricted_current R h2 m B hB).
Proof.
have h:=@euclidean_characteristic_current_representable R h2 m B hB.
by rewrite euclidean_characteristic_current_restriction in h.
Qed.

(** Source for [euclidean_restricted_current_set_congruence]: the
    literal set is the only datum of the restricting operation,
    supporting the exact final W of Federer 4.1.32, p. 393.
    Arbitrary measurable witnesses are retained. *)
Theorem euclidean_restricted_current_set_congruence (R:realType)
    (h2:(1+1:R)!=0) m (B C:set (R_n R m))
    (hB:measure_measurable (@euclidean_lebesgue_measure R m) B)
    (hC:measure_measurable (@euclidean_lebesgue_measure R m) C):
  B=C->@euclidean_fundamental_restricted_current R h2 m B hB=
    @euclidean_fundamental_restricted_current R h2 m C hC.
Proof.
move=>hSet;subst C.
have hProof:hB=hC:=Prop_irrelevance _ _.
by rewrite hProof.
Qed.
