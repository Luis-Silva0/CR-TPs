from sage.all import *
import hashlib


class ELGamal:

    def __init__(self, lambda_parameter):

        self.lambda_parameter = lambda_parameter
        self.q = 0
        self.p = 0
        self.g = 0
    
    
    def setup(self):

        q_bits = self.lambda_parameter
        p_min_bits = self.lambda_parameter * ceil(log(self.lambda_parameter, 2))

        self.q = random_prime(pow(2,(q_bits+1))-1, False, lbound=pow(2,q_bits))

        # Para calcular o p temos que ter em conta as seguintes restrições: q | (p-1) e |p| >= λ × |λ|
        # Para calcular o p de forma a cumprir os requisitos, usamos a seguinte fórmula: p = k*q + 1, sendo apenas necessário verificar se para qualquer k, k*q + 1 é primo

        found_p = False

        tries = []
        max_tries = pow(2,(p_min_bits-q_bits))-1 - pow(2,(p_min_bits-q_bits-1))
        curr = 0

        while not found_p and curr < (max_tries/2):

            k_bits = p_min_bits - q_bits
            k = ZZ.random_element(pow(2,(k_bits-1)), pow(2,k_bits)-1)

            if k%2 == 1:
                k += 1

            cand_p = k*self.q + 1

            if cand_p not in tries:
                if cand_p.is_prime() and cand_p.bit_length() >= p_min_bits:
                    self.p = cand_p
                    found_p = True
                else:
                    tries.append(cand_p)
                    curr += 1

        while True:
            h = ZZ.random_element(2, self.p - 1)
            g = pow(h, (self.p - 1) // self.q, self.p)
            if g != 1: 
                break
        
        self.g = g

    

    def key_gen(self):

        sk = ZZ.random_element(1,self.q-1)
        h = pow(self.g, sk, self.p)
        pk = (self.p, self.q, self.g, h)

        return sk, pk

    
    def enc(self, pk, m):

        (p, q, g, h) = pk
        w = ZZ.random_element(1,q-1)
        r = pow(g, w, p)
        k = pow(h, w, p)
        c = (r, (m*k) % p)

        return c
    

    def dec(self,sk,c):

        r,h = c
        k = pow(r, sk, self.p)
        k_inv = inverse_mod(Integer(k), Integer(self.p))
        m = pow(h*k_inv, 1, self.p)

        return m




lambda_parameter = 128

msg = b"Change the world. My final message. Goodbye."

elgamal = ELGamal(lambda_parameter)

elgamal.setup()

sk, pk = elgamal.key_gen()

c = elgamal.enc(pk, int.from_bytes(msg))

r = elgamal.dec(sk,c)
print("Message before encryption: ", msg)
print("Message after decryption: ", r)

#-------------------------------------------------------------------------------------------#

def hash_h(tau,y):
    h = hashlib.sha512()

    tau_bytes = tau.to_bytes((int(tau).bit_length() + 7) // 8, 'big')

    bytesToHash = tau_bytes + y

    h.update(bytesToHash)

    ha = h.digest()
    ha = ha[:lambda_parameter]
    hashValue = int.from_bytes(ha, 'big')
    
    return hashValue


def hash_g(tau, length):
    h = hashlib.sha512()

    tau_bytes = tau.to_bytes((int(tau).bit_length() + 7) // 8, 'big')

    bytesToHash = tau_bytes

    while len(bytesToHash) < length:
        bytesToHash = bytesToHash + tau_bytes

    h.update(bytesToHash)
    ha = h.digest()
    ha = ha[:length]
    hashValue = int.from_bytes(ha, 'big')

    return ha

def deterministic_core(tau,r,pk):
    (p, q, g, h) = pk

    c1 = pow(g, r, p)

    s = pow(h, r, p)

    c2 = (tau * s) % p

    return c1, c2

def encFO(pk,x):

    tau = ZZ.random_element(pow(2,(lambda_parameter - 1)), pow(2,lambda_parameter) - 1)
    y = bytes(a ^ b for a,b in zip(x, hash_g(tau, len(x))))
    r = hash_h(tau,y)
    c = deterministic_core(tau,r,pk)


    return (y,c)

def decFO(sk,pk,y,c):
    tau = ELGamal.dec(elgamal,sk,c)
    r = hash_h(tau,y)
    msg = 0

    if c != deterministic_core(tau,r,pk):
        print("Message integrity violated during transport")
    
    else:
        msg = bytes(a^b for a,b in zip(y,hash_g(tau, len(y))))

    return msg



y, c = encFO(pk,msg)

rer = decFO(sk,pk,y,c)
print("Message before encryption: ", msg)
print("Message after decryption: ", rer)

#-----------------------------------------------------------------------------------------#

def encKEM(pk, x):
    p,q,g,h = pk

    tau = ZZ.random_element(pow(2,(lambda_parameter - 1)), pow(2,lambda_parameter) - 1)
    y = bytes(a ^ b for a,b in zip(x, hash_g(tau,len(x))))
    r = hash_h(tau,y)
    e = pow(g, r, p)
    k = pow(h, r, p)
    c = k^tau

    return (y, e, c)

def decKEM(sk, pk, result):
    (y,e,c) = result
    p,q,g,h = pk
    msg = 0
    
    k = pow(e, sk, p)
    tau = c^k

    r = hash_h(tau,y)

    e_check = pow(g,r,p)

    if e != e_check:
        print("Message integrity violated during transport")
    
    else:
        msg = bytes(a^b for a,b in zip(y,hash_g(tau,len(y))))
    
    return msg

result = encKEM(pk,msg)

decr = decKEM(sk,pk,result)

print("Message before encryption: ", msg)
print("Message after decryption: ", decr)

#---------------------------------------------------------------------------#


