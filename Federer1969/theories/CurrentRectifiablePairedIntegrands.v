(** Federer (1969), 4.1.30, p. 388:
    the two displayed image-current integrands
    pair the actual unnormalised exterior image
    and the actual full-fibre density with
    the given form. These are abbreviations
    of the preceding public partial postcomposition;
    no new representative or choice is exposed. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading AlternatingForms AlternatingPairing PartialFunctionUP
  PartialFunctionSourcePostcomposition ExtendedRealOrderTopology
  CurrentRectifiableDifferentialImageSealed CurrentRectifiableImageDensity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

(** Source for [current_rectifiable_action_integrand]: the
    literal first scalar integrand of
    4.1.30, p. 388, on the
    actual approximate-differential domain. Critical points
    remain in this unnormalised domain. *)
Definition current_rectifiable_action_integrand (R:realType) n nu m
    (W:R_n R n->Prop) (G:R_n R n->R_n R nu)
    (xi:R_n R n->exterior_power (R_n R n) m)
    (k:R_n R nu->A_m (R_n R nu) R^o m):=
  partial_function_source_postcompose
    (@CurrentRectifiableDifferentialImage.value R n nu m W G xi)
    (fun x v=>(pairing v (k (G x)))%:E:extended_real_line R).

(** Source for [current_rectifiable_image_pairing]: the literal
    second scalar integrand of 4.1.30,
    p. 388, with exactly the
    full-fibre density's original partial domain. *)
Definition current_rectifiable_image_pairing (R:realType)
    (h2:(1+1:R)!=0) n nu m
    (W:R_n R n->Prop) (G:R_n R n->R_n R nu)
    (xi:R_n R n->exterior_power (R_n R n) m)
    (k:R_n R nu->A_m (R_n R nu) R^o m):=
  partial_function_source_postcompose
    (@current_rectifiable_image_density R h2 n nu m W G xi)
    (fun y v=>(pairing v (k y))%:E:extended_real_line R).

(** Source for [current_rectifiable_action_integrand_graph]: every
    value of the first integral in
    4.1.30, p. 388, uses the
    actual original unnormalised exterior coefficient. *)
Theorem current_rectifiable_action_integrand_graph (R:realType) n nu m
    W G xi k x t:
  partial_function_graph (@current_rectifiable_action_integrand R n nu m W G xi k) x t<->
  exists v,partial_function_graph
    (@CurrentRectifiableDifferentialImage.value R n nu m W G xi) x v /\
    (pairing v (k (G x)))%:E=t.
Proof. exact:partial_function_source_postcompose_graph. Qed.

(** Source for [current_rectifiable_image_pairing_graph]: every
    value of the second integral in
    4.1.30, p. 388, uses the
    actual original full-fibre vector sum. *)
Theorem current_rectifiable_image_pairing_graph (R:realType)
    (h2:(1+1:R)!=0) n nu m W G xi k y t:
  partial_function_graph (@current_rectifiable_image_pairing R h2 n nu m W G xi k) y t<->
  exists v,partial_function_graph
    (@current_rectifiable_image_density R h2 n nu m W G xi) y v /\
    (pairing v (k y))%:E=t.
Proof. exact:partial_function_source_postcompose_graph. Qed.
