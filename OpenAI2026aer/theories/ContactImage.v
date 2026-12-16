(** OpenAI (2026), Lemma 4.1. The top-dimensional current of
    a bounded open set is invariant under a Lipschitzian map
    agreeing with the identity off the set. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct ComplexCharacteristic MeasureUP MeasureFiniteClosure
  EuclideanDistributionMeasureContext EuclideanLebesgueDimensions
  LipschitzUP LipschitzBasic CoveringFamilyUP CurrentSpaces CurrentBoundary
  CurrentSupportGeometry CurrentSupportLinearUnion CurrentCompactTopUniqueness
  EuclideanCharacteristicCurrent EuclideanFundamentalCurrent
  CurrentCharacteristicComplement CurrentCharacteristicSupportClosure
  CurrentCharacteristicBoundarySupport CharacteristicBoundaryTwoSidedSupport
  FlatCurrentsUP FlatCurrentBoundary CurrentLipschitzCompactImage
  CurrentBoundedOpenCharacteristicProperties CurrentFlatLipschitzPushforwardUP
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBasic
  CurrentFlatIdentityPushforward CurrentFlatLipschitzPushforwardBoundary
  CurrentFlatLipschitzSupportAgreement.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ContactImage.
Variable R : realType.
Variable p : nat.
Local Notation n := p.+1.
Local Notation h2 := (real_two_nonzero R).
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  norm_full_domain_interior NX x).
Local Notation spt d := (@current_support R h2 n Full hFull d).
Local Notation bd := (@current_boundary R h2 n p Full hFull).
Local Notation flat d := (@is_flat_current R h2 n d Full hFull).
Variable A : set XT.
Hypothesis oa : open A.
Local Notation ma := (@euclidean_distribution_measure_open R n A oa).
Local Notation T := (@euclidean_characteristic_current R h2 n A ma).

(** Source for [aer_contact_interior_support]: blueprint br:thm:retraction.
    The two complementary characteristic currents sum to the
    fundamental current, whose support contains every point. *)
Lemma aer_contact_interior_support : A `<=` spt n T.
Proof.
move=> x ax.
pose mc := @measure_measurable_complement R X
  (@euclidean_lebesgue_measure R n) A ma.
pose S := @euclidean_characteristic_current R h2 n (~` A) mc.
have le := @current_support_linear_union R h2 n n Full hFull 1 T S.
rewrite scale1r (@euclidean_characteristic_current_complement_sum
  R h2 n A ma mc) in le.
case: (le x (@fundamental_current_point_in_support R h2 n x))=> // sx.
have out := @euclidean_characteristic_current_support_closure
  R h2 n (~` A) mc x sx.
by rewrite -((closure_id _).1 (open_closedC oa)) in out.
Qed.

Variable f : XT -> XT.
Hypothesis lip : is_locally_metric_lipschitz setT f.
Hypothesis fixed : forall x, ~ A x -> f x = x.

(** Source for [aer_contact_image]: blueprint br:thm:retraction.
    The boundary of the image is fixed. Uniqueness for compact
    currents of top degree gives the covering assertion. *)
Theorem aer_contact_image : metric_set_bounded A -> A `<=` f @` A.
Proof.
move=> bounded y ay.
have [ft [ct _]] := @bounded_open_characteristic_current_properties
  R h2 n A ma oa bounded (ex_intro _ y ay).
have fb : flat p (bd T).
  have [K kt] := ft; exists K.
  exact (@flat_current_boundary_supported R h2 n p Full hFull K T kt).
have agree x (hx : spt p (bd T) x) : f x = x.
  apply: fixed.
  have out := (@euclidean_characteristic_boundary_support R h2 p
    A ma x hx).2.
  by rewrite -((closure_id _).1 (open_closedC oa)) in out.
have lid : @is_locally_metric_lipschitz R XT XT Full id.
  apply: metric_lipschitz_is_local; exists 1.
  split=> //; split=> // x z _ _; by rewrite mul1r.
pose into := fun (_ : X) (_ : True) => I.
pose S := @CurrentFlatLipschitzPushforward.value R h2 n n n
  Full Full hFull hFull f into lip T ft.
have fs : flat n S := (@CurrentFlatLipschitzPushforward.laws R h2 n n n
  Full Full hFull hFull f into lip T ft).1.
have cs : @compact XT (spt n S).
  have [K ks] := fs.
  exact (@flat_supported_current_compact R h2 n n Full hFull K S ks).
have same : S = T.
  apply: (@current_compact_top_boundary_unique R h2 n p
    Full hFull S T cs ct (erefl _)).
  rewrite /S (@current_flat_lipschitz_pushforward_boundary R h2 n n p
    Full Full hFull hFull f into lip T ft fb).
  rewrite (@current_flat_lipschitz_support_agreement R h2 n n p
    Full Full hFull hFull f id into into lip lid (bd T) fb agree).
  exact (@current_flat_lipschitz_identity_pushforward R h2 n p
    Full hFull into lid (bd T) fb).
have sy : spt n S y by rewrite same; apply: aer_contact_interior_support.
have [x _ eqn] := @current_flat_lipschitz_pushforward_support R h2 n n n
  Full Full hFull hFull f into lip T ft y sy.
exists x=> //; apply: contrapT=> out.
by rewrite (fixed out) in eqn; apply: out; rewrite eqn.
Qed.
End ContactImage.
