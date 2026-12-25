module

import Mathlib

variable {α : Type*} [BooleanRing α]

theorem T331C1 (a: α):a+a=0:= by
  ring
  have h1:(a+a)*(a+a)=a*2 := by
    have h2:a*2=a+a := by ring
    rw[h2]
    apply BooleanRing.mul_self (a + a)
  have h3:(a+a)*(a+a)=a*4 := by
    ring
    have h4:a^2=a*a := by
      ring
    have h5:a^2=a := by
      rw[h4]
      apply BooleanRing.mul_self a
    rw[h5]
  rw[h3] at h1
  have h6:a*2=a*4-a*2 := by ring
  rw[h1] at h6
  rw[h6]
  ring
