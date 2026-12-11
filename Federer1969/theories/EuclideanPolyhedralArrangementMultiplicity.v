(** Federer (1969), 4.1.32, p. 393: combine
    all signed simplex coefficients on each common
    original closed region. Its actual current is
    one scalar multiple of the literal unit Euclidean
    region current. The scalar is the finite sum
    of the contributing coefficients. Reuse exact
    compact-cut linearity and the preceding region
    inclusion/zero alternative.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  finfun classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct CurrentSpaces CurrentIntegrationCriterion
  CurrentRepresentableLinear CompactCurrentSetRestriction
  CompactPolyhedralRestrictionAlgebra EuclideanLebesgueDimensions
  EuclideanCharacteristicRestriction EuclideanRestrictionLaws
  EuclideanRestrictedCompactSupport PolyhedralConvexCellDefinitions
  PolyhedralFiniteArrangement EuclideanPolyhedralArrangementPiece MeasureUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section EuclideanPolyhedralArrangementMultiplicity.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables j q:nat.
Local Notation n:=j.+1.
Local Notation X:=(R_n R n).
Local Notation Full:=(fun _:X=>True).
Local Notation hFull:=(fun (x:X) (_:True)=>@norm_full_domain_interior R X
  (inner_norm (@euclidean_inner_productP R n)) x).
Local Notation Leb:=(@euclidean_lebesgue_measure R n).
Local Notation C:=(@current_space R h2 n Full hFull n).
Variable I:finType.
Variable K:set X.
Hypothesis hK:@is_compact_polyhedral_region R n K.
Variable W:I->set X.
Hypothesis hW:forall i,@is_compact_polyhedral_region R n (W i).
Hypothesis hMeas:forall i,measure_measurable Leb (W i).
Variable a:'I_q->Hom X R^o.
Variable c:'I_q->R.
Hypothesis hEffective:forall k,a k!=0.
Variable P:I->pred 'I_q.
Hypothesis hDescription:forall i x,W i x<->forall k,P i k->a k x<=c k.
Variable b:I->R.
Local Notation E:=(fun i=>@euclidean_fundamental_restricted_current R h2 n (W i) (hMeas i)).
Local Notation hE:=(fun i=>@euclidean_restricted_current_representable R h2 n (W i) (hMeas i)).
Local Notation T:=(\sum_i b i*:E i).
Hypothesis hT:@is_integration_representable_current R h2 n n Full hFull T.
Variable sign:{ffun 'I_q->bool}.
Local Notation A:=(@polyhedral_arrangement_region R n q K a c sign).
Local Notation hA:=(@polyhedral_arrangement_region_polyhedral R n q K a c sign hK).
Local Notation hAMeas:=(@compact_euclidean_region_measurable R n A hA.1).

(** Source for [euclidean_polyhedral_arrangement_multiplicity]:
    each common closed region has the literal scalar
    multiplicity obtained by summing the coefficients
    of the original regions containing it, supporting
    the final decomposition in 4.1.32, p. 393.
    A failed side contributes only a proved zero
    lower-plane current. Coefficients may be signed,
    the finite index may be empty, and no
    representative or cutting-boundary nullity hypothesis
    is added. *)
Theorem euclidean_polyhedral_arrangement_multiplicity:
  @current_compact_set_restriction R h2 n n Full hFull A hA.1 T hT=
    (\sum_i b i*(if pselect (A `<=` W i) then 1 else 0))*:
      (@euclidean_fundamental_restricted_current R h2 n A hAMeas).
Proof.
have hSum:=@compact_polyhedral_restriction_sequence_sum R h2 n n Full hFull
  A hA I (index_enum I) b E hE hT.
change (@current_compact_set_restriction R h2 n n Full hFull A hA.1 T hT=
  \sum_i b i*:@current_compact_set_restriction R h2 n n Full hFull A hA.1 (E i) (hE i))
  in hSum.
rewrite hSum scaler_suml;apply:eq_bigr=>i _.
rewrite (@euclidean_polyhedral_arrangement_piece R h2 j q K (W i) hK (hW i)
  a c hEffective (P i) (hDescription i) sign (hMeas i) (hE i)).
case:(pselect (A `<=` W i))=>hSide;by rewrite ?mulr1 ?mulr0 ?scaler0 ?scale0r.
Qed.
End EuclideanPolyhedralArrangementMultiplicity.
