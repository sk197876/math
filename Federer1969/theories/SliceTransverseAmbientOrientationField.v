(** Federer (1969), 4.3.11, p. 449: the unsigned compact
    chart uses the actual normalized orientation of
    its inverse differential. Apply the class-one
    orienting-field laws of 4.1.31, p. 389, and the
    normalized exterior word of 3.2.25, p. 261. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals topology.
From Federer Require Import ModuleQuotient Hom RealNormUP NormMetric NormDifferentialUP NormClassOneUP
  NormRegularity NormClassZeroTopology HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm ExteriorGrading ExteriorNorm EuclideanDifferentialOrientation
  EuclideanDifferentialOrientationContinuity EuclideanClassOneOrientationContinuity EuclideanLinearMaps
  TangentConeUP TangentConeLocal CurrentCoefficientNorms SubmanifoldOrientationUP IsotropyGroupTopology.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AmbientOrientationField.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables N m : nat.
Local Notation E a := (R_n R a).
Local Notation NX a := (inner_norm (@euclidean_inner_productP R a)).
Local Notation hNX a := (inner_norm_real_norm (@euclidean_inner_productP R a)).
Local Notation XT a := (real_norm_metric_space (hNX a)).
Local Notation VT := (real_norm_metric_space (@current_vector_mass_real_norm R h2 N m)).
Variables (B W : set (XT N)) (V : set (XT m)).
Local Notation Q := (B `&` W).
Local Notation QT := (set_type Q).
Local Notation ZT := (set_type V).
Variables (Phi : E N->E m) (Psi : E m->E N) (J : E m->Hom (E m) (E N)).
Hypotheses (hW : forall x,W x -> norm_domain_interior (NX N) W x)
  (hPhi : norm_class_zero (NX N) (NX m) W Phi)
  (hJ : is_norm_class_one_field (NX m) (NX N) V Psi J)
  (hInjective : forall u,V u -> injective (J u))
  (hRange : forall u,V u -> norm_tangent_cone (NX N) B (Psi u)=range (J u))
  (hMaps : forall x,Q x -> V (Phi x) /\ Psi (Phi x)=x).
Local Notation eta := (fun x : QT=>(euclidean_differential_orientation (J (Phi (set_val x))) : VT)).

(** Source for [slice_transverse_ambient_orientation_field]:
    the actual continuous unit field carried by one
    coordinate patch in Federer 4.3.11, p. 449. *)
Theorem slice_transverse_ambient_orientation_field :
  @is_submanifold_orienting_field R h2 N m Q eta.
Proof.
pose liftW (x : QT) : set_type W := exist _ (set_val x) (mem_set (set_valP x).2).
have hLiftW : continuous liftW.
  apply: ((@continuousP QT (set_type W) liftW).2)=> A [O hO <-].
  change (@open QT (set_val @^-1` O)).
  exact: ((@continuousP QT (XT N) set_val).1 (@set_type_val_continuous (XT N) Q) O hO).
have hPhiW := @norm_class_zero_restriction_continuous R (E N) (E m) (NX N) (NX m) (hNX N) (hNX m) W Phi hPhi.
have hPhiQ : continuous (fun x : QT=>(Phi (set_val x):XT m)).
  move=> x; exact: (continuous_comp (hLiftW x) (hPhiW (liftW x))).
pose liftV (x : QT) : ZT := exist _ (Phi (set_val x)) (mem_set (@hMaps (set_val x) (set_valP x)).1).
have hLiftV : continuous liftV.
  apply: ((@continuousP QT ZT liftV).2)=> A [O hO <-].
  exact: ((@continuousP QT (XT m) (fun x : QT=>Phi (set_val x))).1 hPhiQ O hO).
have hEta := @euclidean_class_one_orientation_continuous R h2 m N V Psi J hJ hInjective.
constructor.
- move=> x; exact: continuous_comp (hLiftV x) (hEta (liftV x)).
- move=> x; exact: (euclidean_differential_orientation_unit_simple
    (@hInjective (Phi (set_val x)) (@hMaps (set_val x) (set_valP x)).1)).1.
- move=> x.
  change (@exterior_norm R h2 (E N) (@euclidean_inner_product R N)
    (@euclidean_inner_productP R N) m (eta x)= 1).
  have e : h2=euclidean_two_nonzero R := Prop_irrelevance _ _.
  rewrite e.
  exact: (euclidean_differential_orientation_unit_simple
    (@hInjective (Phi (set_val x)) (@hMaps (set_val x) (set_valP x)).1)).2.
move=> x.
have [hParam hI] := @hMaps (set_val x) (set_valP x).
rewrite (@norm_tangent_open_restriction R (E N) (NX N) B W (set_val x) (@hW _ (set_valP x).2)).
have hR := @hRange (Phi (set_val x)) hParam.
rewrite hI in hR.
exact: (etrans hR (esym (euclidean_differential_orientation_associated (@hInjective _ hParam)))).
Qed.
End AmbientOrientationField.
