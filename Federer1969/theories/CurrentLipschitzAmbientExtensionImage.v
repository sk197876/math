(** Federer (1969), 4.1.28, p. 385:
    use a Kirszbraun extension only as an ambient
    representative of the original open-source chart.
    Source restriction, target restriction and original
    domain agreement identify the actual currents.
    The global extension need not map its whole
    source into the original target U. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct LipschitzUP LipschitzBasic CurrentSpaces
  CurrentOpenRestriction FlatCurrentsUP CurrentFlatLipschitzPushforwardSealed
  CurrentApproximationOpenRestriction CurrentFlatLipschitzSourceNeighbourhood
  CurrentFlatLipschitzTargetNeighbourhood CurrentLipschitzPushforwardExtensional.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section AmbientExtensionImage.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables d n m : nat.
Local Notation X := (R_n R d).
Local Notation Y := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R d)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation MX := (real_norm_metric_space hNX).
Local Notation MY := (real_norm_metric_space hNY).
Local Notation FullX := (fun _ : X => True).
Local Notation FullY := (fun _ : Y => True).
Local Notation hX := (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation hY := (fun (y : Y) (_ : True) => norm_full_domain_interior NY y).
Variables (Z : set X) (U : set Y).
Hypothesis hZ : forall x, Z x -> norm_domain_interior NX Z x.
Hypothesis hU : forall y, U y -> norm_domain_interior NY U y.
Variables f g : X -> Y.
Hypothesis hImage : forall x, Z x -> U (f x).
Hypothesis hLocal : @is_locally_metric_lipschitz R MX MY Z f.
Hypothesis hGlobal : @is_metric_lipschitz R MX MY FullX g.
Hypothesis hAgreement : forall x, Z x -> g x=f x.
Arguments hImage : clear implicits.
Arguments hAgreement : clear implicits.
Local Notation hFullImage := (fun (x : X) (_ : True) => Logic.I).
Local Notation hFullLocal := (@metric_lipschitz_is_local R MX MY FullX g hGlobal).
Local Notation hZFull := (fun (x : X) (_ : Z x) => Logic.I).
Local Notation restrictSource := (@current_open_restriction R h2 d m Z FullX hZ hX hZFull).
Local Notation restrictTarget := (@current_open_restriction R h2 n m U FullY hU hY
  (fun _ _ => Logic.I)).

(** Source for [current_lipschitz_ambient_extension_image]:
    the original open-source chart and a global
    agreeing Lipschitz extension give identical actual
    image currents after restriction, supporting 4.1.28,
    p. 385. Only the actual source support
    must lie in Z; its flat index need
    not be identified with that support. *)
Theorem current_lipschitz_ambient_extension_image
    (S : @current_space R h2 d FullX hX m)
    (hS : @is_flat_current R h2 d m FullX hX S)
    (hSupport : @current_support R h2 d FullX hX m S `<=` Z)
    (hRestricted : @is_flat_current R h2 d m Z hZ (restrictSource S)) :
  restrictTarget (@CurrentFlatLipschitzPushforward.value R h2 d n m
    FullX FullY hX hY g hFullImage hFullLocal S hS)=
  @CurrentFlatLipschitzPushforward.value R h2 d n m Z U hZ hU
    f hImage hLocal (restrictSource S) hRestricted.
Proof.
pose hGImage := fun (x : X) (hx : Z x) =>
  eq_ind_r U (@hImage x hx) (@hAgreement x hx).
pose hGLocal := @metric_local_lipschitz_domain_restriction R MX MY
  FullX Z g hZFull hFullLocal.
have hSource := @current_flat_lipschitz_pushforward_open_restriction R h2 d n m
  FullX Z FullY hX hZ hY hZFull g hFullImage hFullLocal S hS hSupport hRestricted.
have hTarget := @current_flat_lipschitz_target_neighbourhood_restriction R h2 d n m
  Z U FullY hZ hU hY g hGImage
  (fun _ _ => Logic.I) (fun _ _ => Logic.I) hGLocal (restrictSource S) hRestricted.
have hDomain := @current_flat_lipschitz_pushforward_domain_agreement R h2 d n m
  Z U hZ hU g f hGImage hImage hGLocal hLocal hAgreement
  (restrictSource S) hRestricted.
exact (eq_trans (congr1 (fun Q => restrictTarget Q) hSource) (eq_trans hTarget hDomain)).
Qed.
End AmbientExtensionImage.
