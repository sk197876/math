(** Federer (1969), 4.1.25 and 4.1.30,
    pp. 383 and 388: the original complete
    fibre sum is zero when every summand
    is defined and zero. No countability or
    nonempty-fibre premise is required. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal.
From Federer Require Import RealNormUP GrassmannAbbreviations ExteriorGrading
  CurrentCoefficientNorms PartialFunctionUP PartialFunctionBasic
  PartialFunctionExtensionUP NonnegativeSum NonnegativeSumSupport
  CurrentAreaFibreSumUP CurrentAreaFibreSumExistence CurrentAreaFibreSumZero
  CurrentAreaFibreDensitySealed.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_zero_fibre_density]: the zero
    complete-fibre sum in 4.1.30, p. 388,
    from the already proved 4.1.25 fibre laws.
    Its actual graph is retained at every target point. *)
Theorem current_zero_fibre_density (R:realType) (h2:(1+1:R)!=0)
    (X:choiceType) n m (f:X->R_n R n)
    (u:partial_function X (exterior_power (R_n R n) m)):
  (forall x,partial_function_graph u x 0)->
  forall y,partial_function_graph
    (@CurrentAreaFibreDensity.value R h2 X n m f u) y 0.
Proof.
move=>hZero y.
pose V:=exterior_power (R_n R n) m.
have hExtension:is_partial_function_total_extension u (fun _ : X=>(0:V)).
  move=>x v hValue;exact:partial_function_single_valued (hZero x) hValue.
have hDomain x:f x=y->partial_function_domain u x.
  move=>_;exists 0%R;exact:hZero.
have hFinite:(nonnegative_sum [set x|f x=y]
    (fun _ : X=>(@current_vector_mass R h2 n m (0%R:V))%:E) < +oo)%E.
  rewrite (real_seminorm_zero (@current_vector_mass_real_norm R h2 n m).1).
  rewrite (nonnegative_sum_zero (fun x (_:f x=y)=>erefl (0%E : \bar R))).
  exact:ltry.
have[v hSum]:=@current_area_fibre_sum_exists R h2 X n m f u
  (fun _ : X=>(0:V)) y hExtension hDomain hFinite.
have hV:v=0.
  apply:(@current_area_fibre_sum_zero R h2 X n m f u y v hSum).
  move=>x a _ hValue;exact:esym (hExtension x a hValue).
apply:(@CurrentAreaFibreDensity.laws R h2 X n m f u y 0%R).2.
by rewrite -hV.
Qed.
